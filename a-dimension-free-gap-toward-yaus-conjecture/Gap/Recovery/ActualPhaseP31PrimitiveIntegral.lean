module
public import Gap.Recovery.ActualPhaseP31CommonTensor
public import Gap.Recovery.WeakRecoveryRepresentative
public import Gap.Geometry.CommonScalarPrimitiveEnergy

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ}

set_option maxHeartbeats 1100000 in
theorem actual_round_primitive_graph_bound (hn : 0<n) :
    ∃ M≥0,∀ {l : ℝ}(hl:0≤l)(hl₁:l≤1)(F:RoundL2 n),‖roundPrimitiveGraphMap hn hl F‖≤M*‖F‖ := by
  let T := shiftedRoundLoad (n:=n) 1 1
  let hT := bijective_shiftedRoundLoad hn zero_lt_one zero_lt_one
  let S := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT.1)
    (LinearMap.range_eq_top.mpr hT.2)
  let M := 3*‖S.symm.toContinuousLinearMap‖
  refine ⟨M,by positivity,?_⟩
  intro l hl hl₁ F
  let J:=roundHeatL2Primitive hn hl
  let P:=roundHeatL2At hn l
  have hJ : ‖J F‖≤l*‖F‖ := by
    change ‖∫ r in 0..l,roundHeatL2At hn r F‖≤_
    simpa only [sub_zero,abs_of_nonneg hl,mul_comm ‖F‖] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=l)
        (fun r _=>roundHeatOperator_norm_apply_le (actual_heat_kernel hn) r F)
  have hP : ‖P F‖≤‖F‖:=roundHeatOperator_norm_apply_le (actual_heat_kernel hn) l F
  change ‖S.symm.toContinuousLinearMap (J F+(F-P F))‖≤_
  refine (S.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  calc
    _ ≤ ‖S.symm.toContinuousLinearMap‖*(l*‖F‖+(‖F‖+‖F‖)) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hJ ((norm_sub_le _ _).trans (add_le_add le_rfl hP)))) (norm_nonneg _)
    _ ≤ M*‖F‖:=by
      unfold M
      have hz := mul_le_mul_of_nonneg_right hl₁ (norm_nonneg F)
      have hp := mul_le_mul_of_nonneg_left hz (norm_nonneg S.symm.toContinuousLinearMap)
      nlinarith only [hp]

variable {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A}
  {X : CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}

def actualP31CommonCharge {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) (t:ℝ) (x:Amb n) : ℝ :=
  if t∈Ioc 0 T then ρ x*W.val t x else 0

theorem actualP31CommonCharge_memLp {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) (t:ℝ) : MemLp (actualP31CommonCharge W t) 2 (round n) := by
  by_cases ht:t∈Ioc 0 T
  · have he:actualP31CommonCharge W t=(fun x=>ρ x*W.val t x) := by
      funext x
      unfold actualP31CommonCharge
      rw [if_pos ht]
    rw [he]
    exact actualP31CommonSourceLp W t ht
  · have he:actualP31CommonCharge W t=(fun _=>0) := by
      funext x
      unfold actualP31CommonCharge
      rw [if_neg ht]
    rw [he]
    exact memLp_const 0

def actualP31CommonChargeLp {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) (t:ℝ) : RoundL2 n :=
  (actualP31CommonCharge_memLp W t).toLp (actualP31CommonCharge W t)

theorem actualP31CommonCharge_measurable {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) : Measurable (Function.uncurry (actualP31CommonCharge W)) :=
  ((pair.1.continuous.measurable.comp measurable_snd).mul W.measurable_val).ite
    (measurable_fst measurableSet_Ioc) measurable_const

theorem actualP31CommonChargeLp_stronglyMeasurable {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) : StronglyMeasurable (actualP31CommonChargeLp W) := by
  let : SecondCountableTopology (RoundL2 n):=roundLp_two_secondCountable n ℝ
  exact stronglyMeasurable_L2_slices (round n) (Function.uncurry (actualP31CommonCharge W))
    (actualP31CommonCharge_measurable W) (actualP31CommonChargeLp W)
      (fun t=>(actualP31CommonCharge_memLp W t).coeFn_toLp)

def actualP31CommonGraph {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) (h t : ℝ) : RoundDomain n :=
  s⁻¹ • roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) (actualP31CommonChargeLp W t)

set_option maxHeartbeats 3200000 in
theorem actualP31CommonGraph_at {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) {h t : ℝ}(hh:0<h)(ht:t∈Ioc 0 T) :
    actualP31CommonGraph W h t=actualP31CommonPrimitive W h t hh ht := by
  have hEq:actualP31CommonChargeLp W t=(actualP31CommonSourceLp W t ht).toLp (fun x=>ρ x*W.val t x) := by
    apply Lp.ext
    filter_upwards [(actualP31CommonCharge_memLp W t).coeFn_toLp,(actualP31CommonSourceLp W t ht).coeFn_toLp] with x hx hy
    change actualP31CommonChargeLp W t x = _
    rw [show actualP31CommonChargeLp W t x=actualP31CommonCharge W t x from hx,hy]
    simp [actualP31CommonCharge,ht]
  unfold actualP31CommonGraph actualP31CommonPrimitive closedRecoveryPrimitive
  rw [hEq]
  apply congrArg (fun z:RoundDomain n=>s⁻¹ • z)
  let J (l : NNReal) := roundPrimitiveGraphMap hn l.val_nonneg
      ((actualP31CommonSourceLp W t ht).toLp (fun x=>ρ x*W.val t x))
  have hTime : (⟨max 0 (h*t),le_max_left 0 (h*t)⟩:NNReal)=⟨h*t,mul_nonneg hh.le ht.1.le⟩ :=
    NNReal.eq (max_eq_right (mul_nonneg hh.le ht.1.le))
  change J ⟨max 0 (h*t),le_max_left 0 (h*t)⟩=J ⟨h*t,mul_nonneg hh.le ht.1.le⟩
  rw [hTime]

set_option maxHeartbeats 3200000 in
theorem actualP31CommonGraph_stronglyMeasurable {B : Transport.Range X c C T} {f : ℝ→ℝ}
    (W:ActualP31CommonJet B f) {h:ℝ} :
    StronglyMeasurable (actualP31CommonGraph W h) := by
  let H:ℝ→ℝ×RoundL2 n:=fun t=>(h*t,actualP31CommonChargeLp W t)
  let J:ℝ×RoundL2 n→RoundDomain n:=fun z=>roundPrimitiveGraphMap hn (le_max_left 0 z.1) z.2
  have hH:StronglyMeasurable H:=((continuous_const.mul continuous_id).stronglyMeasurable : StronglyMeasurable (fun t:ℝ=>h*t)).prodMk
    (actualP31CommonChargeLp_stronglyMeasurable W)
  have hJ:Continuous J:=roundPrimitiveGraphMap_joint_continuous hn
  exact (hJ.comp_stronglyMeasurable hH).const_smul (s⁻¹:ℝ)

end YauGap.Recovery
