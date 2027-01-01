module

public import Gap.Angular.MaskSmooth
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open Set Filter
open scoped ContDiff Topology

@[expose] public section

namespace YauGap

/-- A single smooth cutoff for every dimension and every dyadic width. -/
noncomputable def dyadicAmplitudeCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((4-x^2)/3)

theorem dyadicAmplitudeCutoff_smooth : ContDiff ℝ ∞ dyadicAmplitudeCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem dyadicAmplitudeCutoff_one {x : ℝ} (h : |x| ≤ 1) : dyadicAmplitudeCutoff x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have hSq := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs] at hSq
  linarith only [hSq]

theorem dyadicAmplitudeCutoff_zero {x : ℝ} (h : 2 < |x|) : dyadicAmplitudeCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hSq := pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num) h.le 2
  rw [sq_abs] at hSq
  linarith only [hSq]

theorem dyadicAmplitudeCutoff_mem_Icc (x : ℝ) : dyadicAmplitudeCutoff x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem dyadicAmplitudeCutoff_lipschitz : ∃ L : NNReal, LipschitzWith L dyadicAmplitudeCutoff := by
  have hD := dyadicAmplitudeCutoff_smooth.differentiable (by simp)
  have hC : Continuous (deriv dyadicAmplitudeCutoff) :=
    dyadicAmplitudeCutoff_smooth.continuous_deriv (by simp)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn hC.continuousOn
  refine ⟨⟨max M 0,le_max_right _ _⟩, lipschitzWith_of_nnNorm_deriv_le hD (fun x ↦ ?_)⟩
  change ‖deriv dyadicAmplitudeCutoff x‖ ≤ max M 0
  by_cases hx : x ∈ Icc (-2 : ℝ) 2
  · exact (hM x hx).trans (le_max_left _ _)
  · have hab : 2 < |x| := lt_of_not_ge fun h ↦ hx (abs_le.mp h)
    have hN : ∀ᶠ y in 𝓝 x, 2 < |y| := (isOpen_lt continuous_const continuous_abs).mem_nhds hab
    have hEq : dyadicAmplitudeCutoff =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
      hN.mono fun _ hy ↦ dyadicAmplitudeCutoff_zero hy
    rw [hEq.deriv_eq,deriv_const,norm_zero]
    exact le_max_right _ _

end YauGap
