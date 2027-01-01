module
public import Gap.Recovery.ActualPhaseP31CostFields
public import Gap.Recovery.ActualPhaseP31FiniteProduct

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer RankOne
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f) (h:ℝ)

def P31rotatedNormal (t:ℝ) (x:Amb n):End n:=
  tensorRotationHeat hn (h*t).toNNReal (normalChargeTensor ρ A (W.val t)) x
def P31rotatedScalar (t:ℝ) (x:Amb n):ℝ:=
  scalarRotationHeat hn (h*t).toNNReal (ρ*(W.val t)) x
def P31rotatedStress (t:ℝ) (x:Amb n):End n:=
  tensorRotationHeat hn (h*t).toNNReal (stressSource ρ A (W.val t)) x
def P31rotatedCurrent (t:ℝ) (x:Amb n):Amb n:=
  vectorRotationHeat hn (h*t).toNNReal (fun y=>ρ y • A y (W.grad t y)) x
def P31rotatedFisher (t:ℝ) (x:Amb n):ℝ:=
  scalarRotationHeat hn (h*t).toNNReal (fun y=>ρ y*(⟪A y (W.grad t y),W.grad t y⟫_ℝ/W.val t y)) x

set_option maxHeartbeats 2000000 in
theorem actual_P31_rotated_fields_measurable :
    Measurable (Function.uncurry (P31rotatedNormal W h))∧
    Measurable (Function.uncurry (P31rotatedScalar W h))∧
    Measurable (Function.uncurry (P31rotatedStress W h))∧
    Measurable (Function.uncurry (P31rotatedCurrent W h))∧
    Measurable (Function.uncurry (P31rotatedFisher W h)):=by
  let π(q:(ℝ×Amb n)×Amb n):ℝ×Amb n:=(q.1.1,q.2)
  have hπ:Measurable π:=measurable_fst.fst.prodMk measurable_snd
  have hρ:Measurable (fun z:(ℝ×Amb n)×Amb n=>ρ z.2):=pair.1.continuous.measurable.comp measurable_snd
  have hA:Measurable (fun z:(ℝ×Amb n)×Amb n=>A z.2):=pair.2.1.continuous.measurable.comp measurable_snd
  have hW:Measurable (W.val.uncurry∘π):=W.measurable_val.comp hπ
  have hdW:Measurable (W.grad.uncurry∘π):=W.measurable_grad.comp hπ
  have hC:Measurable (fun z:(ℝ×Amb n)×Amb n=>complement A z.2):=
    (continuous_complement pair.2.1.continuous).measurable.comp measurable_snd
  have hh:Measurable (fun z:ℝ×Amb n=>h*z.1):=measurable_const.mul measurable_fst
  refine ⟨moving_tensor hn hh measurable_snd ((hρ.mul hW).smul hC),
    moving_scalar hn hh measurable_snd (hρ.mul hW),
    moving_tensor hn hh measurable_snd ((hρ.mul hW).smul hA),?_,?_⟩
  · exact moving_vector hn hh measurable_snd (hρ.smul ((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hdW)))
  · unfold P31rotatedFisher
    apply moving_scalar hn (q:=fun z:ℝ×Amb n=>fun y=>ρ y*(⟪A y (W.grad z.1 y),W.grad z.1 y⟫_ℝ/W.val z.1 y)) hh measurable_snd
    exact (hρ.mul ((((continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hdW)).inner hdW).div hW))

set_option maxHeartbeats 2000000 in
theorem actual_P31_rotated_normal_scalar_bound {t:ℝ}(ht:t∈Ioc 0 T)(hh:0<h):
    ∀ᵐx∂round n,
      ‖Geometry.tensorCoordinates (P31rotatedNormal W h t x)‖≤2*p.upper ∧
      P31rotatedScalar W h t x∈Icc 0 (2*p.upper):=by
  let g:=ρ*(W.val t)
  have hg:Measurable g:=pair.1.continuous.measurable.mul (Measurable.of_uncurry_left W.measurable_val)
  have hp:0<p.upper:=by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hB(x:Amb n)(hx:‖x‖=Real.sqrt n):g x∈Icc 0 (2*p.upper):=by
    have hr:0≤ρ x:=(pair.2.2.2 x hx).1.le
    exact ⟨mul_nonneg hr (W.bounded t x).1,(mul_le_mul (p.le_upper x hx) (W.bounded t x).2 (W.bounded t x).1 hp.le).trans_eq (mul_comm _ _)⟩
  have hi:= (actualP31CommonSourceLp W t ht).integrable (by norm_num)
  have he:(fun x=>ρ x*|W.val t x|)=g:=by ext x;rw [abs_of_nonneg (W.bounded t x).1];rfl
  filter_upwards [round_support n] with x hx
  have hq:=round_heat_borel_positive_bound hn hg hB (mul_pos hh ht.1) hx
  have hU:‖Geometry.tensorCoordinates (P31rotatedNormal W h t x)‖≤
      heatApply (kernel n) (h*t) g x:=by
    have hN:=(normalCharge_rotation_heat_integrable hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val) hi).2.1 x hx
    rwa [he] at hN
  exact ⟨hU.trans hq.2,by
    unfold P31rotatedScalar
    rw [scalarRotationHeat_eq_heatApply_borel hn (mul_pos hh ht.1) hg hx]
    exact hq⟩

set_option maxHeartbeats 1700000 in
theorem actual_P31_current_slice_L2 {t:ℝ}(ht:t∈Ioc 0 T)(hh:0<h):
    let C x:=ρ x • A x
    MemLp (P31rotatedCurrent W h t) 2 (round n)∧
      (∫x,‖P31rotatedCurrent W h t x‖^2∂round n)≤
      ∫x,‖C x (W.grad t x)‖^2∂round n :=by
  intro C
  have hC:Continuous C:=pair.1.continuous.smul pair.2.1.continuous
  have hSL:MemLp (fun x=>C x (W.grad t x)) 2 (round n):=phase_memLp_fiber (W.weak t ht).2.1 hC
  have hSm:Measurable (fun x=>C x (W.grad t x)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hC.measurable.prodMk (Measurable.of_uncurry_left W.measurable_grad))
  unfold P31rotatedCurrent
  exact ⟨actual_vector_heat_memLp hn (mul_pos hh ht.1) hSm (hSL.integrable (by norm_num)),
    actual_vector_heat_L2_cost hn (mul_pos hh ht.1) hSm hSL⟩

end YauGap.Recovery
