module
public import Gap.Recovery.ActualPhaseP31AccumulatedFields

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer RankOne
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}
  {B:Transport.Range X c C T}{f:ℝ→ℝ}
  (W:ActualP31CommonJet B f) {h:ℝ}(hh:0<h)

include hh in
set_option maxHeartbeats 2200000 in
theorem actual_P31_rotated_fields_late_bound {a:ℝ}(ha:0<a):
    let ν:=(logTime T).restrict (Ioi a)
    ∃ M≥0,∀ᵐz∂(round n).prod ν,
      ‖Geometry.tensorCoordinates (P31rotatedNormal W h z.2 z.1)‖≤M ∧
      ‖P31rotatedScalar W h z.2 z.1‖≤M∧
      ‖P31rotatedStress W h z.2 z.1‖≤M:=by
  intro ν
  let μ:=round n
  have hMe:=actual_P31_rotated_fields_measurable W h
  have hρ:0<p.upper:=by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  have hProj:Continuous (fun x:Amb n=>proj x):=continuous_proj
  obtain ⟨K,hK⟩:=norm_ae_bounded_round (round_support n) hProj.continuousOn
  let M:=2*p.upper*(1+max K 0)
  have hM:0≤M:=by unfold M;positivity
  have hB:2*p.upper≤M:=le_mul_of_one_le_right (by positivity) (by linarith [le_max_right K 0])
  have hMeas:MeasurableSet {z:ℝ×Amb n|‖Geometry.tensorCoordinates (P31rotatedNormal W h z.1 z.2)‖≤M∧
      ‖P31rotatedScalar W h z.1 z.2‖≤M∧‖P31rotatedStress W h z.1 z.2‖≤M}:=
    (measurableSet_le (((tensorCoordinatesCLM n).continuous.measurable.comp hMe.1).norm) measurable_const).inter
      ((measurableSet_le hMe.2.1.norm measurable_const).inter (measurableSet_le hMe.2.2.1.norm measurable_const))
  have hE:∀ᵐz∂ν.prod μ,
      ‖Geometry.tensorCoordinates (P31rotatedNormal W h z.1 z.2)‖≤M∧
      ‖P31rotatedScalar W h z.1 z.2‖≤M∧‖P31rotatedStress W h z.1 z.2‖≤M:=by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    filter_upwards [ae_restrict_of_ae (ae_time T)] with t ht
    filter_upwards [actual_P31_rotated_normal_scalar_bound W h ht hh,hK,round_support n] with x hx hKx hsph
    have hU:‖P31rotatedNormal W h t x‖≤2*p.upper:=
      (le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)).trans hx.1
    have hP:P31rotatedStress W h t x =Transfer.projected (P31rotatedNormal W h t) (P31rotatedScalar W h t) x:=
      (actual_projected_heat_eq hn (mul_pos hh ht.1) pair (Measurable.of_uncurry_left W.measurable_val) (W.weak t ht).1 hsph).symm
    have hq:‖P31rotatedScalar W h t x‖≤2*p.upper:=by rw [Real.norm_of_nonneg hx.2.1];exact hx.2.2
    refine ⟨hx.1.trans hB,hq.trans hB,?_⟩
    rw [hP]
    unfold Transfer.projected
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    refine (add_le_add (mul_le_mul hq (hKx.trans (le_max_left K (0:ℝ))) (norm_nonneg _) (by positivity)) hU).trans_eq ?_
    unfold M;ring
  exact ⟨M,hM,Measure.measurePreserving_swap.quasiMeasurePreserving.ae hE⟩

set_option maxHeartbeats 2000000 in
theorem actual_P31_rotated_fields_early_zero
    {a:ℝ}(hCut:∀t∈Ioc 0 T,t≤a→∀x,‖x‖=Real.sqrt n→x∉centralBand c C s X.scale t)
    {t:ℝ}(ht:t∈Ioc 0 T)(hta:t≤a):
    ∀ᵐx∂round n,P31rotatedNormal W h t x=0∧P31rotatedScalar W h t x=0∧
      P31rotatedStress W h t x=0∧P31rotatedCurrent W h t x=0∧P31rotatedFisher W h t x=0:=by
  have he:∀ᵐx∂round n,W.val t x=0∧W.grad t x=0:=
    (round_support n).mono fun x hx=>W.support t ht x (hCut t ht hta x hx)
  filter_upwards [rotation_ae hn (h*t).toNNReal he] with x hx
  have hN:P31rotatedNormal W h t x=0:=by
    unfold P31rotatedNormal tensorRotationHeat
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with g hg
    have hz:normalChargeTensor ρ A (W.val t) ((g:End n) x)=0:=by
      apply ContinuousLinearMap.ext
      intro v
      simp [normalChargeTensor,hg.1]
    unfold rotateTensor
    rw [hz,mul_zero]
    exact (zero_mul (g:End n))
  have hq:P31rotatedScalar W h t x=0:=by
    unfold P31rotatedScalar scalarRotationHeat
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with g hg
    simp [hg.1,zero_smul]
  have hP:P31rotatedStress W h t x=0:=by
    unfold P31rotatedStress tensorRotationHeat
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with g hg
    have hz:stressSource ρ A (W.val t) ((g:End n) x)=0:=by
      apply ContinuousLinearMap.ext
      intro v
      simp [stressSource,hg.1]
    unfold rotateTensor
    rw [hz,mul_zero]
    exact (zero_mul (g:End n))
  have hD:P31rotatedCurrent W h t x=0:=by
    unfold P31rotatedCurrent vectorRotationHeat
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with g hg
    unfold rotateVector
    simp [hg.2]
  have hJ:P31rotatedFisher W h t x=0:=by
    unfold P31rotatedFisher scalarRotationHeat
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with g hg
    simp [hg.2]
  exact ⟨hN,hq,hP,hD,hJ⟩
end YauGap.Recovery
