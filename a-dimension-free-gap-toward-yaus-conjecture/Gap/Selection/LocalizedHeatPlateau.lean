module

public import Gap.Recovery.DisplacementHeatChain
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

theorem smoothTransition_derivative_bound :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x, |deriv Real.smoothTransition x| ≤ B := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.continuous
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x
  by_cases hl : x < 0
  · have hE : (fun y : ℝ => (0:ℝ)) =ᶠ[𝓝 x] Real.smoothTransition := by
      filter_upwards [Iio_mem_nhds hl] with y hy
      exact (Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le).symm
    rw [((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hE.symm).deriv,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  by_cases hu : 1 < x
  · have hE : (fun y : ℝ => (1:ℝ)) =ᶠ[𝓝 x] Real.smoothTransition := by
      filter_upwards [Ioi_mem_nhds hu] with y hy
      exact (Real.smoothTransition.one_of_one_le (mem_Ioi.mp hy).le).symm
    rw [((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq hE.symm).deriv,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)
  exact ((Real.norm_eq_abs _).symm.trans_le (hB x ⟨le_of_not_gt hl,le_of_not_gt hu⟩)).trans
    (le_max_right _ _)

/-- A smooth separating exponential weight, constant on the two source
regions. Its gradient bound does not grow with the gap in level space. -/
def heatPlateau (α a d x : ℝ) := (α*d)*Real.smoothTransition ((x-a)/d)

theorem heatPlateau_smooth (α a d : ℝ) : ContDiff ℝ ∞ (heatPlateau α a d) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const d))

theorem heatPlateau_zero {α a d x : ℝ} (hd : 0 < d) (hx : x ≤ a) :
    heatPlateau α a d x = 0 := by
  rw [heatPlateau,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le),
    mul_zero]

theorem heatPlateau_const {α a d x : ℝ} (hd : 0 < d) (hx : a+d ≤ x) :
    heatPlateau α a d x = α*d := by
  rw [heatPlateau,Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith only [hx])),mul_one]

theorem heatPlateau_deriv_bound {B α a d : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B)
    (hα : 0 ≤ α) (hd : 0 < d) (x : ℝ) :
    |deriv (heatPlateau α a d) x| ≤ α*B := by
  have h₁ : HasDerivAt (fun y : ℝ => (y-a)/d) (1/d) x := by
    simpa only [sub_zero,id_eq] using ((hasDerivAt_id x).sub_const a).div_const d
  have h₂ : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x-a)/d)) ((x-a)/d) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hD : deriv (heatPlateau α a d) x = α*deriv Real.smoothTransition ((x-a)/d) := by
    have h := ((h₂.comp x h₁).const_mul (α*d)).deriv
    change deriv (heatPlateau α a d) x = _ at h
    rw [h]
    field_simp [hd.ne']
  rw [hD,abs_mul,abs_of_nonneg hα]
  exact mul_le_mul_of_nonneg_left (hB _) hα

theorem heatPlateau_gradient_bound {n : ℕ} {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {B α a d Γ : ℝ} (hB : ∀ x, |deriv Real.smoothTransition x| ≤ B) (hB₀ : 0 ≤ B)
    (hα : 0 ≤ α) (hd : 0 < d) {x : Amb n} (hΓ : ‖gradS g x‖ ≤ Γ) :
    ‖gradS (heatPlateau α a d ∘ g) x‖ ≤ α*B*Γ := by
  rw [YauGap.Recovery.gradS_comp_real (heatPlateau_smooth α a d) hg,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (heatPlateau_deriv_bound hB hα hd (g x)) hΓ (norm_nonneg _) (mul_nonneg hα hB₀)

end YauGap.Selection
