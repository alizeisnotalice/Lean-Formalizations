module
public import R564R566.ParameterLp
public import R564R566.ParameterWeak
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G  →  Ω  →  Ω) (f : I  →  Ω  →  ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))

include hT hf

theorem lastDual_measurable (a:I → G) (last:G) (w:IntWeights) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) : Measurable (lastDual T f a last w φ) := by
  unfold lastDual intAverage Finsupp.sum
  apply Finset.measurable_sum
  intro s hs
  apply Measurable.const_smul
  apply Measurable.mul
  · exact measurable_subtypeVal.comp (hφ.comp (hT _).measurable)
  · exact Finset.measurable_prod _ (fun i _=>Complex.continuous_conj.measurable.comp
      (measurable_subtypeVal.comp ((hf i).comp (hT _).measurable)))

def lastDualLp (a:I → G) (last:G) (w:IntWeights) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) : ParameterL2 μ :=
  (MemLp.of_bound (lastDual_measurable μ T f hT hf a last w φ hφ).aestronglyMeasurable 1
    (ae_of_all μ (lastDual_norm_le T f a last w hw φ))).toLp _

theorem lastDualLp_coe (a:I → G) (last:G) (w:IntWeights) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) :
    lastDualLp μ T f hT hf a last w hw φ hφ =ᵐ[μ] lastDual T f a last w φ :=
  MemLp.coeFn_toLp _

theorem lastDualLp_norm (a:I → G) (last:G) (w:IntWeights) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) : ‖lastDualLp μ T f hT hf a last w hw φ hφ‖ ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖lastDualLp μ T f hT hf a last w hw φ hφ x‖≤1 := by
    filter_upwards [lastDualLp_coe μ T f hT hf a last w hw φ hφ] with x hx
    rw [hx]
    exact lastDual_norm_le T f a last w hw φ x
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one h

omit hT hf

/-- Exact L² square identity, available for actual measurable functions through Lp. -/
theorem parameterL2_norm_sq (g:ParameterL2 μ) : ‖g‖^2=∫ x,‖g x‖^2 ∂μ := by
  rw [Lp.norm_def]
  have h:=lpNorm_eq_integral_norm_rpow_toReal (p:=(2:ℝ≥0∞)) (by norm_num) (by simp)
    (Lp.aestronglyMeasurable g)
  rw [←toReal_eLpNorm] at h
  rw [h]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,one_div,Real.sqrt_eq_rpow] at *
  have hpos : 0≤∫ x,‖g x‖^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  rw [←one_div,←Real.sqrt_eq_rpow,Real.sq_sqrt hpos]

end PTZ.R564R566
