module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace YauGap.Moving

theorem norm_normed_bump_convolution_le (b : ContDiffBump (0 : ℝ)) (f : ℝ → ℝ)
    (M : ℝ) (hM : ∀ x, |f x| ≤ M) (x : ℝ) :
    |((b.normed volume ⋆[lsmul ℝ ℝ, volume] f) x)| ≤ M := by
  rw [← Real.norm_eq_abs, convolution]
  have h := norm_integral_le_of_norm_le (b.integrable_normed.mul_const M)
    (f := fun y => lsmul ℝ ℝ (b.normed volume y) (f (x-y)))
    (ae_of_all _ fun y => by
      rw [lsmul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (b.nonneg_normed (μ := volume) y)]
      exact mul_le_mul_of_nonneg_left (hM _) (b.nonneg_normed y))
  rwa [integral_mul_const, b.integral_normed, one_mul] at h

/-- Smooth approximation preserves global bounds for a compactly supported
C² function and both of its scalar derivatives. -/
theorem exists_smooth_scalar_twojet_approx {f : ℝ → ℝ} (hC : HasCompactSupport f)
    (hf : ContDiff ℝ 2 f) {M : ℝ} (h₀ : ∀ x, |f x| ≤ M)
    (h₁ : ∀ x, |deriv f x| ≤ M) (h₂ : ∀ x, |deriv (deriv f) x| ≤ M) :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j x, |g j x| ≤ M ∧ |deriv (g j) x| ≤ M ∧ |deriv (deriv (g j)) x| ≤ M) ∧
      (∀ x, Tendsto (fun j => g j x) atTop (𝓝 (f x)) ∧
        Tendsto (fun j => deriv (g j) x) atTop (𝓝 (deriv f x)) ∧
        Tendsto (fun j => deriv (deriv (g j)) x) atTop (𝓝 (deriv (deriv f) x))) := by
  let ε := fun j : ℕ => (1 : ℝ)/(j+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  let b (j : ℕ) : ContDiffBump (0 : ℝ) := ⟨ε j/2, ε j, half_pos (hε j), half_lt_self (hε j)⟩
  let B := fun j => (b j).normed volume
  let g := fun j => B j ⋆[lsmul ℝ ℝ, volume] f
  have hb : Tendsto (fun j => (b j).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hF := hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)
  have hD : ContDiff ℝ 1 (deriv f) := (show ContDiff ℝ (1+1) f from hf).deriv'
  have hDD := hD.continuous_deriv_one
  have hBi (j : ℕ) : LocallyIntegrable (B j) volume := (b j).integrable_normed.locallyIntegrable
  have hg₁ (j : ℕ) : deriv (g j) = B j ⋆[lsmul ℝ ℝ, volume] deriv f :=
    funext fun x => (hC.hasDerivAt_convolution_right (lsmul ℝ ℝ) (hBi j) hF x).deriv
  have hg₂ (j : ℕ) : deriv (deriv (g j)) = B j ⋆[lsmul ℝ ℝ, volume] deriv (deriv f) := by
    rw [hg₁]
    exact funext fun x => (hC.deriv.hasDerivAt_convolution_right (lsmul ℝ ℝ) (hBi j) hD x).deriv
  refine ⟨g, ?_, ?_, ?_⟩
  · intro j
    exact (b j).hasCompactSupport_normed.contDiff_convolution_left _ (b j).contDiff_normed
      hf.continuous.locallyIntegrable
  · intro j x
    rw [hg₂, hg₁]
    exact ⟨norm_normed_bump_convolution_le (b j) f M h₀ x,
      norm_normed_bump_convolution_le (b j) (deriv f) M h₁ x,
      norm_normed_bump_convolution_le (b j) (deriv (deriv f)) M h₂ x⟩
  · intro x
    simp only [hg₂]
    simp only [hg₁]
    exact ⟨ContDiffBump.convolution_tendsto_right_of_continuous hb hf.continuous x,
      ContDiffBump.convolution_tendsto_right_of_continuous hb hD.continuous x,
      ContDiffBump.convolution_tendsto_right_of_continuous hb hDD x⟩

end YauGap.Moving
