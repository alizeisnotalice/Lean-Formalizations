module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section

/-!
Weighted local Fourier integrals of finite positive measures. The positivity comparison
is on the integral, obtained by expressing it as an integral of the real inverse kernel
against the product of two copies of the measure.
-/

open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate

namespace R543.GroupedConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Fourier transform of a positive measure with the frequency convention of the paper. -/
noncomputable def fourierMeasure (μ : Measure E) (ξ : E) : ℂ :=
  charFun μ (-(2 * Real.pi) • ξ)

noncomputable def phase (ξ z : E) : ℂ :=
  Complex.exp (⟪z, -(2 * Real.pi) • ξ⟫ * Complex.I)

private theorem phase_norm (ξ z : E) : ‖phase ξ z‖ = 1 := by
  rw [phase]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem phase_sub (ξ x y : E) :
    phase ξ (x - y) = phase ξ x * Complex.exp (⟪y, -(-(2 * Real.pi) • ξ)⟫ * Complex.I) := by
  simp [phase, inner_sub_left, inner_neg_right, sub_mul, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv]
  exact mul_comm _ _

/-- The square of the weighted local Fourier seminorm, with frequency measure `ω`. -/
noncomputable def weightedFourierEnergy (ω : Measure E) (φ : E → ℝ) (μ : Measure E) : ℝ :=
  ∫ ξ, φ ξ * ‖fourierMeasure μ ξ‖ ^ 2 ∂ω

/-- The real part of the inverse Fourier transform of the weight. The cosine makes the
choice of sign in the real-part formula immaterial. -/
noncomputable def inverseKernel (ω : Measure E) (φ : E → ℝ) (z : E) : ℝ :=
  ∫ ξ, φ ξ * (phase ξ z).re ∂ω

private theorem integrate_phase_sub_re (μ : Measure E) [IsFiniteMeasure μ] (ξ : E) :
    (∫ p : E × E, (phase ξ (p.1 - p.2)).re ∂(μ.prod μ)) = ‖fourierMeasure μ ξ‖ ^ 2 := by
  have hint : Integrable (fun p : E × E => phase ξ (p.1 - p.2)) (μ.prod μ) := by
    apply (integrable_const (1 : ℝ)).mono
    · unfold phase
      fun_prop
    · exact Filter.Eventually.of_forall fun p => by simp [phase_norm]
  change (∫ p : E × E, RCLike.re (phase ξ (p.1 - p.2)) ∂(μ.prod μ)) = _
  rw [integral_re hint]
  simp_rw [phase_sub]
  rw [integral_prod_mul (phase ξ)
    (fun y => Complex.exp (⟪y, -(-(2 * Real.pi) • ξ)⟫ * Complex.I))]
  change (charFun μ (-(2 * Real.pi) • ξ) * charFun μ (-(-(2 * Real.pi) • ξ))).re = _
  rw [charFun_neg, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

private theorem weighted_phase_integrable (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (fun q : E × (E × E) => φ q.1 * (phase q.1 (q.2.1 - q.2.2)).re)
      (ω.prod (μ.prod μ)) := by
  apply (hφ.norm.mul_prod (integrable_const (1 : ℝ))).mono
  · apply hφ.aestronglyMeasurable.comp_fst.mul
    unfold phase
    fun_prop
  · filter_upwards with q
    rw [Real.norm_eq_abs, abs_mul, mul_one, norm_norm, ← Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((Complex.abs_re_le_norm _).trans_eq (phase_norm _ _))

/-- Fubini's identity for the weighted Fourier energy of a finite positive measure. -/
theorem weighted_fourier_energy_eq_integral_kernel (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (μ : Measure E) [IsFiniteMeasure μ] :
    weightedFourierEnergy ω φ μ =
      ∫ p : E × E, inverseKernel ω φ (p.1 - p.2) ∂(μ.prod μ) := by
  unfold weightedFourierEnergy inverseKernel
  simp_rw [← integrate_phase_sub_re μ, ← integral_const_mul]
  exact integral_integral_swap (f := fun ξ (p : E × E) => φ ξ * (phase ξ (p.1 - p.2)).re)
    (weighted_phase_integrable ω φ hφ μ)

/-- Integrability of the inverse kernel on pair differences for a finite measure. -/
theorem inverse_kernel_integrable_prod (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable (fun p : E × E => inverseKernel ω φ (p.1 - p.2)) (μ.prod μ) :=
  by simpa only [inverseKernel] using (weighted_phase_integrable ω φ hφ μ).integral_prod_right

omit [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem product_measure_mono {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) : μ.prod μ ≤ ν.prod ν := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.prod_apply hs, Measure.prod_apply hs]
  exact lintegral_mono' h fun x => h _

/-- A nonnegative inverse kernel gives monotonicity under positive measure domination. -/
theorem weighted_fourier_energy_mono (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (hkernel : ∀ z, 0 ≤ inverseKernel ω φ z)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) :
    weightedFourierEnergy ω φ μ ≤ weightedFourierEnergy ω φ ν := by
  rw [weighted_fourier_energy_eq_integral_kernel ω φ hφ μ,
    weighted_fourier_energy_eq_integral_kernel ω φ hφ ν]
  exact integral_mono_measure (product_measure_mono h)
    (Filter.Eventually.of_forall fun p => hkernel (p.1 - p.2))
    (inverse_kernel_integrable_prod ω φ hφ ν)

open scoped MeasureTheory

/-- Convolution by a finite positive measure costs at most the square of its total mass. -/
theorem weighted_fourier_energy_conv_le (ω : Measure E) (φ : E → ℝ)
    (hφ : Integrable φ ω) (hφ₀ : ∀ ξ, 0 ≤ φ ξ)
    (μ ρ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ρ] :
    weightedFourierEnergy ω φ (μ ∗ ρ) ≤ (ρ.real Set.univ) ^ 2 * weightedFourierEnergy ω φ μ := by
  unfold weightedFourierEnergy
  rw [← integral_const_mul]
  have hint (ν : Measure E) [IsFiniteMeasure ν] :
      Integrable (fun ξ => φ ξ * ‖fourierMeasure ν ξ‖ ^ 2) ω := by
    apply (hφ.norm.mul_const ((ν.real Set.univ) ^ 2)).mono
    · apply hφ.aestronglyMeasurable.mul
      have hm : Measurable (fourierMeasure ν) := measurable_charFun.comp (by fun_prop)
      exact (hm.norm.pow_const _).aestronglyMeasurable
    · filter_upwards with ξ
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖fourierMeasure ν ξ‖),
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg (φ ξ)) (sq_nonneg (ν.real Set.univ)))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2)
        (norm_nonneg _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => mul_nonneg (hφ₀ ξ) (sq_nonneg _))
    ((hint μ).const_mul _)
  filter_upwards with ξ
  rw [fourierMeasure, charFun_conv, norm_mul, mul_pow]
  rw [← mul_assoc, mul_comm ((ρ.real Set.univ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le _) 2)
    (mul_nonneg (hφ₀ ξ) (sq_nonneg _))

end R543.GroupedConvolution
