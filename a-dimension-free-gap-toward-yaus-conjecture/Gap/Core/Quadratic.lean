module

public import Gap.Core.Integrability
public import Mathlib.Algebra.QuadraticDiscriminant

/-! # Reverse triangle estimates for quadratic forms on common tests -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology

namespace YauGap

/-- An integrated quadratic inequality. No nondegeneracy is needed. -/
theorem integral_sqroot_dist_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b d : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hd : Integrable d μ)
    (ha0 : 0 ≤ ∫ x, a x ∂μ) (hb0 : 0 ≤ ∫ x, b x ∂μ)
    (hp : ∀ᵐ x ∂μ, ∀ t : ℝ,
      0 ≤ a x * (t * t) + (a x + b x - d x) * t + b x) :
    (Real.sqrt (∫ x, a x ∂μ) - Real.sqrt (∫ x, b x ∂μ)) ^ 2 ≤ ∫ x, d x ∂μ := by
  let l := ∫ x, a x ∂μ
  let r := ∫ x, b x ∂μ
  let q := ∫ x, d x ∂μ
  have hi (t : ℝ) : 0 ≤ l * (t * t) + (l + r - q) * t + r := by
    have h1 := ha.mul_const (t * t)
    have h2 : Integrable (fun x => a x + b x - d x) μ := (ha.add hb).sub hd
    have h3 := h2.mul_const t
    have h4 : Integrable (fun x => a x * (t*t) + (a x + b x - d x)*t) μ := h1.add h3
    have hh : 0 ≤ ∫ x, a x * (t*t) + (a x + b x - d x)*t + b x ∂μ :=
      integral_nonneg_of_ae (hp.mono fun x hx => hx t)
    rw [integral_add h4 hb, integral_add h1 h3, integral_mul_const, integral_mul_const,
      integral_sub (show Integrable (fun x => a x + b x) μ from ha.add hb) hd,
      integral_add ha hb] at hh
    exact hh
  have hq := discrim_le_zero hi
  rw [discrim] at hq
  have key : l + r - q ≤ 2 * Real.sqrt l * Real.sqrt r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
    nlinarith
  change (Real.sqrt l - Real.sqrt r) ^ 2 ≤ q
  nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}
  {f g : Amb n → ℝ}

theorem grad_sub_apply (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Amb n) :
    gradient (f - g) x = gradient f x - gradient g x := by
  simp only [gradient, fderiv_sub (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), map_sub]

theorem IsStress.energy_sqrt_sub_sq (h : IsStress τ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (Real.sqrt (energy τ A f) - Real.sqrt (energy τ A g)) ^ 2 ≤ energy τ A (f - g) := by
  apply integral_sqroot_dist_le (h.energy_integrable hf) (h.energy_integrable hg)
    (h.energy_integrable (hf.sub hg)) (h.energy_nonneg f) (h.energy_nonneg g)
  filter_upwards [h.2.2.2.1] with x hx
  intro t
  rw [show gradient (fun y => f y - g y) x = gradient f x - gradient g x from grad_sub_apply hf hg x]
  have ht := hx.2.2.1 (t • gradient f x + gradient g x)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right] at ht ⊢
  linarith only [ht]

theorem IsStress.variance_integrable (h : IsStress τ A) (hf : Continuous f) :
    Integrable (fun x => (f x - ∫ y, f y ∂τ) ^ 2) τ :=
  h.integrable ((hf.sub continuous_const).pow 2)

theorem IsStress.variance_sqrt_sub_sq (h : IsStress τ A) (hf : Continuous f) (hg : Continuous g) :
    (Real.sqrt (variance τ f) - Real.sqrt (variance τ g)) ^ 2 ≤ variance τ (f - g) := by
  apply integral_sqroot_dist_le (h.variance_integrable hf) (h.variance_integrable hg)
    (h.variance_integrable (hf.sub hg)) (variance_nonneg τ f) (variance_nonneg τ g)
  apply ae_of_all
  intro x t
  simp only [Pi.sub_apply, integral_sub (h.integrable hf) (h.integrable hg)]
  have hp := sq_nonneg (t * (f x - ∫ y, f y ∂τ) + (g x - ∫ y, g y ∂τ))
  linarith only [hp]

end YauGap
