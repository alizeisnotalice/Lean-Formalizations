module

public import Gap.Angular.MaskDerivative
public import Gap.Angular.MarkovMaskBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter
open scoped Topology ContDiff

@[expose] public section

namespace YauGap

theorem cutoffMultiplier_vanishes_near_zero {χ : ℝ → ℝ}
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) :
    ∀ᶠ a : ℝ in 𝓝 0, a ≠ 0 → cutoffMultiplier χ j l a = 0 := by
  let r := (2 : ℝ)^((l : ℝ)-2*(j : ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hv : ∀ᶠ a : ℝ in 𝓝 0, |a| < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with a ha
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ha
  filter_upwards [hv] with a ha hne
  have hlog : Real.logb 2 |a| < (l : ℝ)-2*(j : ℝ) :=
    (Real.logb_lt_iff_lt_rpow (by norm_num) (abs_pos.mpr hne)).mpr ha
  have hpos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hcut : 2 < -((Real.logb 2 |a| - (l : ℝ)) / (j : ℝ)) := by
    rw [← neg_div,lt_div_iff₀ hpos]
    linarith only [hlog]
  exact hsupp _ (hcut.trans_le (neg_le_abs _))

theorem amplitudeMask_smooth {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) :
    ContDiff ℝ ∞ (amplitudeMask χ j l) := by
  rw [contDiff_iff_contDiffAt]
  intro a
  by_cases ha : a = 0
  · subst a
    have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0] amplitudeMask χ j l := by
      filter_upwards [cutoffMultiplier_vanishes_near_zero hsupp hj l] with a hA
      by_cases hza : a = 0
      · simp [hza,amplitudeMask]
      · rw [amplitudeMask_eq_mul,hA hza,mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq heq.symm
  · have hLog : ContDiffAt ℝ ∞ (fun a : ℝ ↦ (Real.logb 2 |a| - (l : ℝ)) / (j : ℝ)) a := by
      simp only [Real.logb,Real.log_abs]
      exact ((((Real.contDiffAt_log).mpr ha).div_const _).sub contDiffAt_const).div_const _
    have hSmooth := contDiffAt_id.mul (hχ.contDiffAt.comp a hLog)
    have hE : amplitudeMask χ j l = fun x ↦ x * (χ ∘ fun y ↦
        (Real.logb 2 |y| - (l : ℝ))/(j : ℝ)) x := funext (amplitudeMask_eq_mul χ j l)
    rw [hE]
    exact hSmooth

theorem amplitudeMask_deriv {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : ∀ x, 2 < |x| → χ x = 0) {j : ℕ} (hj : 0 < j) (l : ℤ) (a : ℝ) :
    deriv (amplitudeMask χ j l) a =
      if a = 0 then 0 else cutoffMultiplier χ j l a + a * deriv (cutoffMultiplier χ j l) a := by
  by_cases ha : a = 0
  · subst a
    have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0] amplitudeMask χ j l := by
      filter_upwards [cutoffMultiplier_vanishes_near_zero hsupp hj l] with a hA
      by_cases hza : a = 0
      · simp [hza,amplitudeMask]
      · rw [amplitudeMask_eq_mul,hA hza,mul_zero]
    rw [ite_eq_left rfl]
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq.symm).deriv
  · have hLog : DifferentiableAt ℝ (fun a : ℝ ↦ (Real.logb 2 |a| - (l : ℝ)) / (j : ℝ)) a := by
      simp only [Real.logb,Real.log_abs]
      exact ((((Real.hasDerivAt_log ha).div_const _).sub_const _).div_const _).differentiableAt
    have hDiff := ((hχ.differentiable (by simp)) _).comp a hLog
    have hC : DifferentiableAt ℝ (cutoffMultiplier χ j l) a := hDiff
    rw [ite_eq_right ha]
    rw [show amplitudeMask χ j l = id * cutoffMultiplier χ j l from
      funext (amplitudeMask_eq_mul χ j l)]
    simpa only [id_eq,one_mul] using ((hasDerivAt_id a).mul hC.hasDerivAt).deriv

end YauGap
