module

public import Gap.Selection.MovingHeatLevel

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

/-- The cutoff equals one on a band of the actual moving scale and is
locally zero outside its fixed enlargement. -/
theorem MovingHeatLevel.source_mask {n : ℕ} (V : MovingHeatLevel n)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ V.limit)
    {B : ℝ} (hB : 0 ≤ B) (j : ℝ) :
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |V.level t x-j| ≤ B → χ =ᶠ[𝓝 x] fun _ => 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → B+4 < |V.level t x-j| → χ =ᶠ[𝓝 x] 0) := by
  obtain ⟨g,hg,hJ⟩ := V.approx t ht htU
  let a := j
  let c₁ := a-B-3
  let c₂ := a+B+3
  let χ x := Real.smoothTransition (g x-c₁)*Real.smoothTransition (c₂-g x)
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (hg.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hg))
  refine ⟨χ,hχ,fun x => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩,?_,?_⟩
  · exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)
  · intro x hx hxB
    have h₁ := abs_le.mp hxB
    have h₂ := abs_le.mp (hJ x hx).1
    have hx₁ : 1 < g x-c₁ := by
      dsimp only [c₁,a]
      linarith only [h₁.1,h₂.2]
    have hx₂ : 1 < c₂-g x := by
      dsimp only [c₂,a]
      linarith only [h₁.2,h₂.1]
    have hL := continuousAt_const.eventually_lt ((hg.continuous.sub continuous_const).continuousAt) hx₁
    have hU := continuousAt_const.eventually_lt ((continuous_const.sub hg.continuous).continuousAt) hx₂
    filter_upwards [hL,hU] with y hyl hyu
    change 1 < g y-c₁ at hyl
    change 1 < c₂-g y at hyu
    change χ y = 1
    simp only [χ,Real.smoothTransition.one_of_one_le hyl.le,Real.smoothTransition.one_of_one_le hyu.le,one_mul]
  · intro x hx hxB
    have h₂ := abs_le.mp (hJ x hx).1
    rcases lt_or_gt_of_ne (show V.level t x-a ≠ 0 by
      intro h
      have he : V.level t x-j = 0 := by dsimp only [a] at h; linarith only [h]
      rw [he,abs_zero] at hxB
      linarith only [hxB,hB]) with hNeg | hPos
    · have hF : g x < c₁ := by
        have h : V.level t x-j < 0 := by dsimp only [a] at hNeg; linarith only [hNeg]
        rw [abs_of_neg h] at hxB
        dsimp only [c₁,a]
        linarith only [hxB,h₂.1]
      have hE : ∀ᶠ y in 𝓝 x, g y < c₁ :=
        hg.continuous.continuousAt.eventually_lt continuousAt_const hF
      filter_upwards [hE] with y hy
      change χ y = 0
      simp only [χ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),zero_mul]
    · have hF : c₂ < g x := by
        have h : 0 ≤ V.level t x-j := by dsimp only [a] at hPos; linarith only [hPos]
        rw [abs_of_nonneg h] at hxB
        dsimp only [c₂,a]
        linarith only [hxB,h₂.2]
      have hE : ∀ᶠ y in 𝓝 x, c₂ < g y :=
        continuousAt_const.eventually_lt hg.continuous.continuousAt hF
      filter_upwards [hE] with y hy
      change χ y = 0
      simp only [χ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),mul_zero]


end YauGap.Selection
