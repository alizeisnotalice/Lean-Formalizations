module
public import Gap.Recovery.Section10.ActualPhaseP32DerivativeProduct
@[expose] public noncomputable section
namespace YauGap.Endpoint
open MeasureTheory Filter Set Geometry Heat Selection Moving Mixed
open scoped ContDiff NNReal ENNReal InnerProductSpace Topology

theorem phase_product_stress_integrable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    {X:Type*}[MeasurableSpace X](ν:Measure X)[SFinite ν]
    {Y:Amb n×X→Amb n}(hY:MemLp Y 2 ((round n).prod ν)):
    Integrable (fun z=>⟪A z.1 (Y z),Y z⟫_ℝ) ((weighted ρ).prod ν):=by
  have hYτ:MemLp Y 2 ((weighted ρ).prod ν):=by
    apply (hY.smul_measure ENNReal.ofReal_ne_top).mono_measure
    rw [←Measure.prod_smul_left]
    exact Measure.prod_mono p.weighted_le le_rfl
  have hM:=((pair.2.1.continuous.stronglyMeasurable.comp_measurable measurable_fst).aestronglyMeasurable :
    AEStronglyMeasurable (fun z:Amb n×X=>A z.1) ((weighted ρ).prod ν))
  have hApply:Continuous (fun z:End n×Amb n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  refine (hYτ.integrable_norm_pow (p:=2) (by norm_num)).mono'
    ((hApply.comp_aestronglyMeasurable (hM.prodMk hYτ.aestronglyMeasurable)).inner hYτ.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1] with z hz
  rw [Real.norm_of_nonneg (hz.2.2.1 _)]
  exact hz.2.2.2.1 _

theorem phase_product_scalar_costs {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
    (p:RoundDensityBounds ρ)(pair:SmoothPair ρ A)
    {X:Type*}[MeasurableSpace X](ν:Measure X)[SFinite ν]
    {Y:Amb n×X→Amb n}(hYm:Measurable Y)(hY:MemLp Y 2 ((round n).prod ν))
    {e:Amb n×X→ℝ}(he:Measurable e){D:ℝ}(hD:0≤D)(hB:∀z,|e z|≤D):
    let F z:=e z • Y z
    MemLp F 2 ((round n).prod ν)∧
    (∫ z,‖F z‖^2∂(round n).prod ν)≤D^2*(∫ z,‖Y z‖^2∂(round n).prod ν)∧
    (∫ z,⟪A z.1 (F z),F z⟫_ℝ∂(weighted ρ).prod ν)≤
      D^2*(∫ z,⟪A z.1 (Y z),Y z⟫_ℝ∂(weighted ρ).prod ν):=by
  intro F
  let μ:=(round n).prod ν
  let τ:=(weighted ρ).prod ν
  have hFm:Measurable F:=he.smul hYm
  have hFL:MemLp F 2 μ:=by
    refine (hY.norm.const_mul D).mono' hFm.aestronglyMeasurable ?_
    apply ae_of_all
    intro z
    simp only [F,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hD,abs_of_nonneg (norm_nonneg (Y z))]
    exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)
  refine ⟨hFL,?_,?_⟩
  · rw [←integral_const_mul]
    apply integral_mono_ae (hFL.integrable_norm_pow (p:=2) (by norm_num))
      ((hY.integrable_norm_pow (p:=2) (by norm_num)).const_mul _)
    apply ae_of_all
    intro z
    simp only [F,norm_smul,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hB z) 2) (sq_nonneg _)
  · rw [←integral_const_mul]
    apply integral_mono_ae (phase_product_stress_integrable p pair ν hFL)
      ((phase_product_stress_integrable p pair ν hY).const_mul _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae pair.2.2.1.2.2.2.1] with z hz
    simp only [F,map_smul,real_inner_smul_left,real_inner_smul_right]
    have he':e z^2≤D^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
    nlinarith only [mul_le_mul_of_nonneg_right he' (hz.2.2.1 (Y z))]
end YauGap.Endpoint
