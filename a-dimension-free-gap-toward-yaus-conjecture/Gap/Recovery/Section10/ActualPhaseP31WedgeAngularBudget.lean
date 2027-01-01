module
public import Gap.Recovery.ActualPhaseP31MovingWedgeCompare
public import Gap.Recovery.ActualPhaseP31CommonProfile
public import Gap.Core.Comparison.CommonWedge
public import Gap.Recovery.Section10.PhaseWedgeJoint
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}{p:∀k,RoundDensityBounds (I k).ρ}
  {L:NNReal}{Nmin:ℕ→ℕ}{j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)

set_option maxHeartbeats 1800000 in
theorem phase_P31_psi_wedge_dom (hK:0<K)(hj:j∈Finset.Icc 2 J)(i:ℕ)(hi:i∈P.indices)
    {W:Amb (I k).dim→ℝ}(hW:Charge W)(hWL:W=ᵐ[weighted (I k).ρ](P.Q i).weight)
    (t:ℝ){l:ℝ}(hl:0<l)(x:Amb (I k).dim)(hx:‖x‖=Real.sqrt (I k).dim)(a:Amb (I k).dim):
    c j*(3/16:ℝ)^4*wedgeDensity (I k).dim l (I k).ρ (I k).A (P.sec10Psi i t) x a≤
      wedgeDensity (I k).dim l (I k).ρ (I k).A (W*actualPhaseCenterBump (P.Q i) t) x a:=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let d:=c j*(3/16:ℝ)^4
  have hd:0<d:=mul_pos (hc j) (by norm_num)
  let F:=W*actualPhaseCenterBump (P.Q i) t
  let G:=fun y=>d*P.sec10Psi i t y
  have hG:Measurable G:=(P.sec10Psi_measurable i t).const_mul _
  have hF:Measurable F:=hW.meas.mul (actualPhaseCenterBump_mask_at (P.Q i) (r.scale_pos k) t).charge.meas
  have hGF:G≤ᵐ[τ]F:=by
    filter_upwards [hWL] with y hy
    have hψ:=activationEnlargement_between K (P.ctx i t y)
    have hW₀:0≤(P.Q i).weight y:=((P.Q i).weight_bounded (r.scale_pos k).le).1 y
    change d*P.sec10Psi i t y≤W y*actualPhaseCenterBump (P.Q i) t y
    rw [hy]
    by_cases h:P.sec10Psi i t y>0
    · have he:0<P.phasePsi i t y:=h
      have hDom: d≤(P.Q i).weight y*(commonScaleFactor (P.Q i) phaseP31CommonProfile t y)^2:=(actual_phase_P31_source_dominates_windows P hK hj i hi t y).2 he
      exact (mul_le_of_le_one_right hd.le hψ.2).trans hDom
    · have hψ₀:P.sec10Psi i t y=0:=le_antisymm (le_of_not_gt h) hψ.1
      rw [hψ₀,mul_zero]
      exact mul_nonneg hW₀ (actualPhaseCenterBump_bounds (P.Q i) t y).1
  obtain ⟨M,hM⟩:=hW.bdd
  have hB:∀ᵐy∂τ,|G y|≤max d M∧|F y|≤max d M:=by
    filter_upwards [(I k).pair.2.2.1.2.1] with y hy
    have hψ:=activationEnlargement_between K (P.ctx i t y)
    have hBump:=actualPhaseCenterBump_bounds (P.Q i) t y
    constructor
    · change |d*activationEnlargement K (P.ctx i t y)|≤_
      rw [abs_of_nonneg (mul_nonneg hd.le hψ.1)]
      exact (mul_le_of_le_one_right hd.le hψ.2).trans (le_max_left _ _)
    · change |W y*actualPhaseCenterBump (P.Q i) t y|≤_
      rw [abs_mul,abs_of_nonneg hBump.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) hBump.2).trans ((hM y hy).trans (le_max_right _ _))
  have he:=phase_wedge_density_monotone hn (I k).pair hG hF (hd.le.trans (le_max_left d M)) hB hGF hl hx a
  have heq:wedgeDensity n l (I k).ρ (I k).A G x a=d*wedgeDensity n l (I k).ρ (I k).A (P.sec10Psi i t) x a:=by
    unfold wedgeDensity
    rw [←integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    unfold G
    ring
  rw [heq] at he
  exact he

set_option maxHeartbeats 2400000 in
theorem phase_P31_dynamic_wedge_budget (hK:0<K)(hj:j∈Finset.Icc 2 J)
    (W:ℕ→Amb (I k).dim→ℝ)(hW:∀i∈P.indices,Charge (W i))
    (hWL:∀i∈P.indices,W i=ᵐ[weighted (I k).ρ](P.Q i).weight)
    (hLaw:∀i∈P.indices,raw ((I k).ρ*W i)=(P.Q i).law)
    (Bwide:∀i∈P.indices,Transport.Range (P.Q i) (1/256) 64 T)
    (Y:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)(hY:∀i∈P.indices,Measurable (Function.uncurry (Y i)))
    (hTan:∀i∈P.indices,∀ᵐt∂logTime T,∀ᵐx∂round (I k).dim,⟪Y i t x,x⟫_ℝ=0)
    {K₀ K₁:ℝ}(hK₀:0≤K₀)(hK₁:0≤K₁)
    (hProj:∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i t x))∂round (I k).dim)≤ENNReal.ofReal K₀)
    (hGrad:ENNReal.ofReal (r.s k)*recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (‖Y i t x‖^2)∂round (I k).dim)≤ENNReal.ofReal K₁):
    ∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (wedgeDensity (I k).dim (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i t x))∂round (I k).dim)≤
      ENNReal.ofReal ((2*K₀+3072*restrictedCoeff 1 64*K₁)/(c j*(3/16:ℝ)^4)):=by
  let n:=(I k).dim
  let s:=r.s k
  let d:=c j*(3/16:ℝ)^4
  let R:=3072*restrictedCoeff 1 64
  have hd:0<d:=mul_pos (hc j) (by norm_num)
  have hs:0<s:=r.scale_pos k
  have hR:0≤R:=by unfold R restrictedCoeff;positivity
  intro β hβ
  let A i:=spatial (round n) T (fun t x=>wedgeDensity n (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i t x))
  let B i:=spatial (round n) T (fun t x=>directionCost (zero_lt_two.trans_le (I k).dim_ge) (β*t) (I k).ρ (I k).A (W i*actualPhaseCenterBump (P.Q i) t) x (Y i t x))
  let G i:=∫⁻t,∫⁻x,ENNReal.ofReal (‖Y i t x‖^2)∂round n∂logTime T
  let Z i:=spatial (round n) T (fun t x=>wedgeDensity n (β*t) (I k).ρ (I k).A (P.sec10Psi i t) x (Y i t x))
  have hA(i:ℕ)(hi:i∈P.indices):A i≤2*B i+ENNReal.ofReal (R*s)*G i:=
    actual_P31_moving_wedge_compare (actualPhaseCenterBump_mask (P.Q i) (Bwide i hi)) hβ (hW i hi) (hLaw i hi) (hY i hi) (hTan i hi)
  have hZ(i:ℕ)(hi:i∈P.indices):Z i≤ENNReal.ofReal d⁻¹*A i:=by
    unfold Z A spatial
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [Comparison.ae_time T] with t ht
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [round_support n] with x hx
    have he:=phase_P31_psi_wedge_dom P hK hj i hi (hW i hi) (hWL i hi) t (mul_pos hβ.1 ht.1) x hx (Y i t x)
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hd.le)).trans' (by rw [←mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]))
  unfold recoveryBracket
  refine (Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl ((hZ i hi).trans (mul_le_mul' le_rfl (hA i hi)))).trans ?_
  have hE:(∑i∈P.indices,P.list.weight i*(ENNReal.ofReal d⁻¹*(2*B i+ENNReal.ofReal (R*s)*G i)))=
    ENNReal.ofReal d⁻¹*(2*(∑i∈P.indices,P.list.weight i*B i)+ENNReal.ofReal R*(ENNReal.ofReal s*(∑i∈P.indices,P.list.weight i*G i))):=by
    rw [ENNReal.ofReal_mul hR]
    simp_rw [Finset.mul_sum,←Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hE]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (hProj β hβ)) (mul_le_mul' le_rfl hGrad))).trans_eq ?_
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul hR,←ENNReal.ofReal_add (by positivity) (mul_nonneg hR hK₁),←ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
  congr 1;unfold R d;ring
end YauGap.Recovery
