module

public import Mathlib
public import WolffQuartic

@[expose] public section

namespace PalomarQ25

open Filter MeasureTheory
open scoped ContDiff Topology

/-- Horizontal space, with ambient dimension n = m + 1. -/
abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

/-- The real test functions in the paper. -/
def Test (f : Space m → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Upper half-space Poisson extension with the prescribed trace at height zero. -/
noncomputable def poisson (f : Space m → ℝ) (x : Space m) (t : ℝ) : ℝ :=
  if 0 < t then
    let s : ℝ := ((m : ℝ) + 1) / 2
    (Real.Gamma s / Real.pi ^ s) *
      ∫ y : Space m, t * f y / (‖x - y‖ ^ 2 + t ^ 2) ^ s
  else f x

/-- The upward boundary derivative U, with the positive t direction pointing inward. -/
noncomputable def upward (f : Space m → ℝ) (x : Space m) : ℝ :=
  derivWithin (poisson f x) (Set.Ici 0) 0

/-- The positive square root of the negative horizontal Laplacian, Λ = -U. -/
noncomputable def halfLaplacian (f : Space m → ℝ) (x : Space m) : ℝ :=
  -upward f x

/-- Integrand of the third variation C in (1). -/
noncomputable def cubicDensity (f : Space m → ℝ) (x : Space m) : ℝ :=
  (upward f x) ^ 3 - 3 * ‖gradient f x‖ ^ 2 * upward f x

/-- The fourth derivative density on p. 2, before the divergence subtraction. -/
noncomputable def fourthDensity (f : Space m → ℝ) (x : Space m) : ℝ :=
  let a := halfLaplacian f
  let A := (a x) ^ 2
  let S := ‖gradient f x‖ ^ 2
  12 * f x * S * (Laplacian.laplacian f x) +
    24 * f x * a x * inner ℝ (gradient f x) (gradient a x) +
    12 * (S - A) * halfLaplacian (fun y => f y * a y) x +
    2 * A ^ 2 + 12 * S * A + 6 * S ^ 2

/-- The coefficient Q of the fourth power of the deformation parameter. -/
noncomputable def quartic (f : Space m → ℝ) : ℝ :=
  (∫ x : Space m, fourthDensity f x) / 24

/-- The functional L_f(θ) in (3), with the sign convention of (2). -/
noncomputable def feedback (f θ : Space m → ℝ) : ℝ :=
  12 * ∫ x : Space m,
    (upward θ x * (‖gradient f x‖ ^ 2 - (upward f x) ^ 2) +
      2 * upward f x * inner ℝ (gradient f x) (gradient θ x))

/-- The dilation θ_R, used at positive R. -/
noncomputable def quadraticTest (φ : Space m → ℝ) (R : ℝ) (x : Space m) : ℝ :=
  R ^ 2 * φ (R⁻¹ • x)

/-- The value on the right side of the limit in Theorem 2. -/
noncomputable def feedbackLimit (f : Space m → ℝ) : ℝ :=
  12 * ((m : ℝ) - 1) * (∫ x : Space m, f x * halfLaplacian f x)

open WolffQuartic
open scoped Gradient RealInnerProductSpace

/-- The two extensions agree on the whole half-line relevant to the right derivative. -/
private theorem poisson_eq_extension (f : Space m → ℝ) (x : Space m) {t : ℝ} (ht : 0 ≤ t) :
    poisson f x t = extension f t x := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [poisson, extension]
  simp only [poisson, if_pos h, extension, if_neg h.ne']
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  unfold WolffQuartic.poissonKernel
  rw [add_comm (t ^ 2) (‖x - y‖ ^ 2)]
  ring

private theorem upward_eq (f : Space m → ℝ) : upward f = upwardTrace f := by
  funext x
  unfold upward upwardTrace
  apply derivWithin_congr
  · intro t ht
    exact poisson_eq_extension f x ht
  · exact poisson_eq_extension f x le_rfl

private theorem half_eq (f : Space m → ℝ) : halfLaplacian f = boundaryLambda f := by
  funext x
  rw [halfLaplacian, upward_eq]
  rfl

/-- The coordinate sum used by the variation formula is the Euclidean Laplacian. -/
private theorem laplacian_eq (f : Space m → ℝ) (hf : ContDiff ℝ ∞ f) (x : Space m) :
    Laplacian.laplacian f x = laplaceX f x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m) ℝ), laplaceX]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply]
  unfold partialD
  rw [fderiv_clm_apply hd (differentiableAt_const (EuclideanSpace.single i (1 : ℝ)))]
  simp [EuclideanSpace.basisFun_apply]

private theorem dot_eq (f g : Space m → ℝ) (x : Space m) :
    gradDotX f g x = inner ℝ (gradient f x) (gradient g x) := by
  have h (u : Space m → ℝ) (i : Fin m) : partialD i u x = (gradient u x) i := by
    rw [partialD, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  simp only [gradDotX, h, PiLp.inner_apply, Real.inner_apply]

private theorem quartic_eq (f : Space m → ℝ) (hf : ContDiff ℝ ∞ f) :
    quartic f = primaryFourth f / 24 := by
  rw [quartic, primaryFourth_eq, originalFourth]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [fourthDensity, half_eq, rawDensity, laplacian_eq f hf, dot_eq,
    gradSq_eq_norm_fderiv_sq, CompactFeedback.norm_fderiv_eq_norm_gradient]
  ring

private theorem feedback_eq (f θ : Space m → ℝ) : feedback f θ = originalFeedback f θ := by
  rw [feedback, ← integral_const_mul, originalFeedback]
  apply integral_congr_ae
  filter_upwards with x
  simp only [upward_eq, upwardTrace]
  ring

/-- Theorem 1, p. 1. The integral in (1) converges absolutely and vanishes. -/
theorem negative_fourth_variation (m : ℕ) (hm : 2 ≤ m) :
    ∃ f : Space m → ℝ, Test f ∧ f ≠ 0 ∧ (∀ x, f (-x) = -f x) ∧
      Integrable (cubicDensity f) ∧ (∫ x : Space m, cubicDensity f x) = 0 ∧
      quartic f < 0 := by
  obtain ⟨f, hn, hc, hf, ho, _, hi, hz, hneg⟩ := lvv_secondConjecture_integrable hm
  refine ⟨f, ⟨hf, hc⟩, hn, ho, ?_, ?_, ?_⟩
  · unfold cubicDensity
    rw [upward_eq f]
    exact hi
  · unfold cubicDensity
    rw [upward_eq f]
    exact hz
  · rw [quartic_eq f hf]
    exact div_neg_of_neg_of_pos hneg (by norm_num)

/-- Theorem 2, p. 1, including its final existence assertion. -/
theorem positive_quadratic_feedback (m : ℕ) (hm : 2 ≤ m)
    (f : Space m → ℝ) (hf : Test f) (hne : f ≠ 0) :
    (∀ φ : Space m → ℝ, Test φ →
      (∀ x y : Space m, ‖x‖ = ‖y‖ → φ x = φ y) →
      (∀ x : Space m, ‖x‖ ≤ 1 → φ x = ‖x‖ ^ 2 / 2) →
      Tendsto (fun R : ℝ => feedback f (quadraticTest φ R)) atTop (𝓝 (feedbackLimit f))) ∧
    0 < feedbackLimit f ∧
    ∃ θ : Space m → ℝ, Test θ ∧ 0 < feedback f θ := by
  obtain ⟨hs, hc⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ hr hq
    simp only [feedback_eq, feedbackLimit, half_eq]
    exact (radialFeedback_limit_pos hm hs hc hne hφ.1 hφ.2 hr hq).1
  · have hm₀ : 0 < m := by omega
    letI : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
    have hm₁ : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    rw [feedbackLimit, half_eq, boundaryLambda_eq_halfLaplacian hs hc]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm₁))
      (CompactFeedback.halfLaplacian_energy_pos hs hc hne)
  · obtain ⟨θ, hθc, hθs, hpos⟩ := exists_positive_originalFeedback hm hs hc hne
    refine ⟨θ, ⟨hθs, hθc⟩, ?_⟩
    rw [feedback_eq]
    exact hpos

end PalomarQ25
