module

public import Gap.Endpoint.MarkerFixedDensityBracket

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Integrate the three parts of the actual exterior estimate. The
two fixed densities live on their own unchanged volume and stress
measures. Only their bounded marker multiplier enters the overlap. -/
theorem exterior_logTime_assembly (ω τ : Measure Ω) [SFinite ω] [SFinite τ]
    (I : Finset ι) {T : ℝ} (m : ι → ℝ≥0∞) {C K : ℝ≥0∞} (hK : K ≠ ∞)
    (F : ι → ℝ × Ω → ℝ≥0∞) (Dω Dτ : ι → Ω → ℝ≥0∞)
    (hF : ∀ i ∈ I, Measurable (F i))
    (hDω : ∀ i ∈ I, Measurable (Dω i)) (hDτ : ∀ i ∈ I, Measurable (Dτ i))
    (hOω : ∀ᵐ x ∂ω, (∑ i ∈ I,∫⁻ t,F i (t,x) ∂logTime T) ≤ C)
    (hOτ : ∀ᵐ x ∂τ, (∑ i ∈ I,∫⁻ t,F i (t,x) ∂logTime T) ≤ C)
    (X E : ι → ℝ → ℝ≥0∞)
    (hPt : ∀ i ∈ I, ∀ᵐ t ∂logTime T, X i t ≤
      K*E i t+(∫⁻ x,F i (t,x)*Dω i x ∂ω)+∫⁻ x,F i (t,x)*Dτ i x ∂τ) :
    (∑ i ∈ I,m i*(∫⁻ t,X i t ∂logTime T)) ≤
      K*(∑ i ∈ I,m i*(∫⁻ t,E i t ∂logTime T))+
      C*(∑ i ∈ I,m i*(∫⁻ x,Dω i x ∂ω))+
      C*(∑ i ∈ I,m i*(∫⁻ x,Dτ i x ∂τ)) := by
  let ν := logTime T
  let V i t := ∫⁻ x,F i (t,x)*Dω i x ∂ω
  let W i t := ∫⁻ x,F i (t,x)*Dτ i x ∂τ
  have hV (i : ι) (hi : i ∈ I) : Measurable (V i) :=
    ((hF i hi).mul ((hDω i hi).comp measurable_snd)).lintegral_prod_right'
  have hW (i : ι) (hi : i ∈ I) : Measurable (W i) :=
    ((hF i hi).mul ((hDτ i hi).comp measurable_snd)).lintegral_prod_right'
  have hBd (i : ι) (hi : i ∈ I) : m i*(∫⁻ t,X i t ∂ν) ≤
      m i*(K*(∫⁻ t,E i t ∂ν))+m i*(∫⁻ t,V i t ∂ν)+m i*(∫⁻ t,W i t ∂ν) := by
    have hh := lintegral_mono_ae (hPt i hi)
    change (∫⁻ t,X i t ∂ν) ≤ ∫⁻ t,K*E i t+V i t+W i t ∂ν at hh
    rw [lintegral_add_right _ (hW i hi),lintegral_add_right _ (hV i hi),
      lintegral_const_mul' _ _ hK] at hh
    simpa only [mul_add] using (mul_le_mul' (a := m i) (b := m i) le_rfl hh)
  have hω := marker_fixed_density_log_bracket ω I m F Dω hF hDω hOω
  have hτ := marker_fixed_density_log_bracket τ I m F Dτ hF hDτ hOτ
  have hAll := Finset.sum_le_sum hBd
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hAll
  have hE : (∑ i ∈ I,m i*(K*(∫⁻ t,E i t ∂ν))) =
      K*(∑ i ∈ I,m i*(∫⁻ t,E i t ∂ν)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]
  rw [hE] at hAll
  exact hAll.trans (add_le_add (add_le_add le_rfl hω) hτ)

end YauGap.Endpoint
