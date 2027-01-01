module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- The unnormalized Hilbert-space variance identity at an intermediate heat
center. The sampled tensors have unit Hilbert norm, as do the line
projections in (P:25). -/
theorem unnormalized_unit_variance
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (ν : Measure Ω) [IsFiniteMeasure ν] (J : Ω → H)
    (hi : Integrable J ν) (hJ : ∀ᵐ j ∂ν, ‖J j‖ = 1)
    (hMass : 0 < ν.real univ) :
    let p := ν.real univ
    let N := ∫ j, J j ∂ν
    ∫ j, ‖J j - p⁻¹ • N‖ ^ 2 ∂ν = p - ‖N‖ ^ 2 / p := by
  let p := ν.real univ
  let N := ∫ j, J j ∂ν
  let center : H := p⁻¹ • N
  change (∫ j, ‖J j - center‖ ^ 2 ∂ν) = p - ‖N‖ ^ 2 / p
  have hNormSq : Integrable (fun j => ‖J j‖ ^ 2) ν :=
    (integrable_const (1 : ℝ)).congr
      (hJ.mono fun j hj => by show (1 : ℝ) = ‖J j‖ ^ 2; rw [hj, one_pow])
  have hInner : Integrable (fun j => ⟪center, J j⟫_ℝ) ν :=
    (innerSL ℝ center).integrable_comp hi
  have heq (j : Ω) : ‖J j - center‖ ^ 2 =
      ‖J j‖ ^ 2 - 2 * ⟪center, J j⟫_ℝ + ‖center‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm (J j) center]
  simp_rw [heq]
  have hadd :
      (∫ j, ‖J j‖ ^ 2 - 2 * ⟪center, J j⟫_ℝ + ‖center‖ ^ 2 ∂ν) =
        (∫ j, ‖J j‖ ^ 2 - 2 * ⟪center, J j⟫_ℝ ∂ν) + ∫ _ : Ω, ‖center‖ ^ 2 ∂ν :=
    integral_add (hNormSq.sub (hInner.const_mul 2)) (integrable_const _)
  have hNormInt : (∫ j, ‖J j‖ ^ 2 ∂ν) = p := by
    rw [integral_congr_ae (hJ.mono fun j hj => by rw [hj, one_pow]), integral_const,
      smul_eq_mul, mul_one]
  rw [hadd, integral_sub hNormSq (hInner.const_mul _), integral_const_mul, hNormInt,
    integral_inner hi center, integral_const, smul_eq_mul]
  change p - 2 * ⟪center, N⟫_ℝ + p * ‖center‖ ^ 2 = _
  have hp : p ≠ 0 := ne_of_gt hMass
  have hp' : 0 ≤ p⁻¹ := inv_nonneg.mpr hMass.le
  rw [show ⟪center, N⟫_ℝ = p⁻¹ * ‖N‖ ^ 2 by
      simp [center, real_inner_smul_left],
    show ‖center‖ = p⁻¹ * ‖N‖ by
      rw [show center = p⁻¹ • N by rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp']]
  field_simp
  ring

/-- For two independent samples from the same unnormalized center law, the
pair angular integral equals the mass times the one-sample variance. -/
theorem pair_angular_eq_mass_mul_unnormalized_unit_variance
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (ν : Measure Ω) [IsFiniteMeasure ν] (J : Ω → H)
    (hi : Integrable J ν) (hJ : ∀ᵐ j ∂ν, ‖J j‖ = 1)
    (hMass : 0 < ν.real univ) :
    let p := ν.real univ
    let N := ∫ j, J j ∂ν
    (∫ j, ∫ j', 1 - ⟪J j, J j'⟫_ℝ ∂ν ∂ν) =
      p * ∫ j, ‖J j - p⁻¹ • N‖ ^ 2 ∂ν := by
  let p := ν.real univ
  let N := ∫ j, J j ∂ν
  change (∫ j, ∫ j', 1 - ⟪J j, J j'⟫_ℝ ∂ν ∂ν) =
    p * ∫ j, ‖J j - p⁻¹ • N‖ ^ 2 ∂ν
  have hInner (c : H) : Integrable (fun j => ⟪c, J j⟫_ℝ) ν :=
    (innerSL ℝ c).integrable_comp hi
  have hcond (j : Ω) : (∫ j', 1 - ⟪J j, J j'⟫_ℝ ∂ν) = p - ⟪N, J j⟫_ℝ := by
    rw [integral_sub (integrable_const _) (hInner _), integral_inner hi, integral_const,
      smul_eq_mul, mul_one, real_inner_comm (J j) N]
  simp_rw [hcond]
  rw [integral_sub (integrable_const _) (hInner _), integral_const, smul_eq_mul,
    integral_inner hi, real_inner_self_eq_norm_sq,
    unnormalized_unit_variance ν J hi hJ hMass]
  change p * p - ‖N‖ ^ 2 = p * (p - ‖N‖ ^ 2 / p)
  have hp : p ≠ 0 := ne_of_gt hMass
  field_simp [hp]

/-- On the exceptional centers `R > ηs/t`, the angular cost `pR`
dominates the square of the threshold because `R ≤ p`. -/
theorem exceptional_projection_centers
    {Ω : Type*} [MeasurableSpace Ω] (ω : Measure Ω)
    {p R : Ω → ℝ≥0∞} (hR : Measurable R) (hRp : ∀ x, R x ≤ p x)
    {threshold : ℝ≥0∞} (hthreshold : threshold ≠ 0) (hfinite : threshold ≠ ∞) :
    ω {x | threshold < R x} ≤ (∫⁻ x, p x * R x ∂ω) / threshold ^ 2 := by
  have hs : MeasurableSet {x | threshold < R x} := measurableSet_lt measurable_const hR
  refine (ENNReal.le_div_iff_mul_le
    (.inl (pow_ne_zero _ hthreshold)) (.inl (ENNReal.pow_ne_top hfinite))).2 ?_
  rw [mul_comm, ← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ {x | threshold < R x}
  · rw [indicator_of_mem hx, pow_two]
    have hx' : threshold ≤ R x := le_of_lt hx
    exact mul_le_mul' (hx'.trans (hRp x)) hx'
  · simp [indicator_of_notMem hx]

end YauGap.Endpoint
