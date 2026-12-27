module

public import R543.FourierEnergy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! The positive-kernel lower bound and the power estimate in the thin-slab argument. -/

namespace R543.SlabContact

open MeasureTheory Set R543.GroupedConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- If the positive inverse kernel is at least `c` on the difference set of `s`, the
weighted Fourier energy controls the square of the mass of `s`. -/
theorem mass_sq_le_weighted_fourier_energy (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (hkernel : ∀ z, 0 ≤ inverseKernel ω φ z)
    (μ : Measure E) [IsFiniteMeasure μ] (s : Set E) (hs : MeasurableSet s) (c : ℝ)
    (hlower : ∀ x ∈ s, ∀ y ∈ s, c ≤ inverseKernel ω φ (x - y)) :
    c * (μ.real s) ^ 2 ≤ weightedFourierEnergy ω φ μ := by
  rw [weighted_fourier_energy_eq_integral_kernel ω φ hφ μ]
  have hint := inverse_kernel_integrable_prod ω φ hφ μ
  calc
    c * (μ.real s) ^ 2 = c * (μ.prod μ).real (s ×ˢ s) := by
      rw [measureReal_prod_prod, pow_two]
    _ ≤ ∫ p in s ×ˢ s, inverseKernel ω φ (p.1 - p.2) ∂(μ.prod μ) :=
      by simpa [smul_eq_mul, mul_comm] using (setIntegral_ge_of_const_le (hs.prod hs) (measure_ne_top _ _)
        (fun p hp => hlower p.1 hp.1 p.2 hp.2) hint.integrableOn)
    _ ≤ ∫ p : E × E, inverseKernel ω φ (p.1 - p.2) ∂(μ.prod μ) :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall fun p => hkernel (p.1 - p.2))

/-- The real-power exponent of the thin-slab bound. Here `s` is a region in the space
of sums and `t` is the original slab. The lower bound on `μ.real s` is the mass of
`m` independent slab samples in the application. -/
theorem thin_slab_bound_of_kernel_and_moment (ω : Measure E) [SFinite ω]
    (φ : E → ℝ) (hφ : Integrable φ ω) (hkernel : ∀ z, 0 ≤ inverseKernel ω φ z)
    (μ σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (s t : Set E) (hs : MeasurableSet s) (m : ℕ) (hm : 0 < m) (r ε c C : ℝ)
    (hr : 0 < r) (hc : 0 < c) (hC : 0 ≤ C)
    (hslab : (σ.real t) ^ m ≤ μ.real s)
    (hlower : ∀ x ∈ s, ∀ y ∈ s, c / r ≤ inverseKernel ω φ (x - y))
    (hupper : weightedFourierEnergy ω φ μ ≤ C * r ^ (-ε)) :
    σ.real t ≤ (C / c) ^ ((2 * (m : ℝ))⁻¹) * r ^ ((1 - ε) / (2 * (m : ℝ))) := by
  have hp : 0 < (2 : ℝ) * m := by positivity
  have hpow : (σ.real t) ^ (2 * m) ≤ (C / c) * r ^ (1 - ε) := by
    have henergy := mass_sq_le_weighted_fourier_energy ω φ hφ hkernel μ s hs (c / r) hlower
    have hsq := pow_le_pow_left₀ (pow_nonneg (by positivity : 0 ≤ σ.real t) _) hslab 2
    have hle := (mul_le_mul_of_nonneg_left hsq (div_nonneg hc.le hr.le)).trans
      (henergy.trans hupper)
    rw [← pow_mul, Nat.mul_comm m 2] at hle
    have hrewrite : (C * r ^ (-ε)) / (c / r) = (C / c) * r ^ (1 - ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
      field_simp <;> ring
    rw [← hrewrite]
    exact (le_div_iff₀ (div_pos hc hr)).mpr (by rwa [mul_comm])
  have h := (Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ σ.real t)
    (by positivity : 0 ≤ (C / c) * r ^ (1 - ε)) hp).mpr (by
      rw [show (2:ℝ)*m = ((2*m:ℕ):ℝ) by push_cast; rfl, Real.rpow_natCast]
      exact hpow)
  rwa [Real.mul_rpow (div_nonneg hC hc.le) (Real.rpow_nonneg hr.le _),
    ← Real.rpow_mul hr.le, ← div_eq_mul_inv] at h

end R543.SlabContact
