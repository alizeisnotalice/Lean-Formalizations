module

public import Gap.Selection.LocalizedActualScale

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

/-- Spatial and time estimates needed to use an actual logarithmic level in
the localized tensor heat argument. `level` includes subtraction of the
central log scale. All estimates are on the physical sphere. -/
structure MovingHeatLevel (n : ℕ) where
  limit : ℝ
  level : ℝ → Amb n → ℝ
  measurable_level : Measurable (Function.uncurry level)
  approx : ∀ r > 0, 2*r ≤ limit → ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧
    ∀ x, ‖x‖ = Real.sqrt n → |level r x-g x| ≤ 1 ∧ ‖gradS g x‖ ≤ 174/Real.sqrt r
  drift : ∀ t > 0, ∀ r ≥ t, 2*r ≤ limit → ∀ x, ‖x‖ = Real.sqrt n →
    -48*Real.log (r/t) ≤ level r x-level t x ∧ level r x-level t x ≤ 96*Real.log (r/t)
  occupation : ∀ T, 2*T ≤ limit → ∀ (j : ℤ) x, ‖x‖ = Real.sqrt n →
    volume {r : ℝ | Real.exp r ≤ T ∧ (j:ℝ)*Real.log 2 ≤ level (Real.exp r) x ∧
      level (Real.exp r) x < ((j:ℝ)+1)*Real.log 2} ≤
    ENNReal.ofReal (8*Real.log 2+Real.log (2^53)/48)

/-- Transfer central and shifted dyadic levels to a later time, including
both signs of the shifted level and the error in the smooth certificate. -/
theorem MovingHeatLevel.separate {n : ℕ} (V : MovingHeatLevel n)
    {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) (hrU : 2*r ≤ V.limit) (B j : ℝ) :
    let d := |j|-2*B-144*Real.log (r/t)-2
    ∃ (g : Amb n → ℝ) (a : ℝ), ContDiff ℝ ∞ g ∧
      (∀ x, ‖x‖ = Real.sqrt n → ‖gradS g x‖ ≤ 174/Real.sqrt r) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |V.level t x| ≤ B → g x ≤ a) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |V.level t x-j| ≤ B → a+d ≤ g x) := by
  let L := Real.log (r/t)
  let d := |j|-2*B-144*L-2
  have hr : 0 < r := ht.trans_le htr
  obtain ⟨g,hg,hD⟩ := V.approx r hr hrU
  have hDrift := V.drift t ht r htr hrU
  by_cases hj : 0 ≤ j
  · refine ⟨g,B+96*L+1,hg,fun x hx => (hD x hx).2,?_,?_⟩
    · intro x hx hB
      have h₁ := (abs_le.mp hB).2
      have h₂ := (abs_le.mp (hD x hx).1).1
      exact (show g x ≤ B+96*L+1 by linarith only [h₁,h₂,(hDrift x hx).2])
    · intro x hx hB
      have h₁ := (abs_le.mp hB).1
      have h₂ := (abs_le.mp (hD x hx).1).2
      change B+96*L+1+d ≤ g x
      dsimp only [d]
      rw [abs_of_nonneg hj]
      linarith only [h₁,h₂,(hDrift x hx).1]
  · refine ⟨fun x => -g x,B+48*L+1,hg.neg,?_,?_,?_⟩
    · intro x hx
      rw [gradS_neg_level,norm_neg]
      exact (hD x hx).2
    · intro x hx hB
      have h₁ := (abs_le.mp hB).1
      have h₂ := (abs_le.mp (hD x hx).1).2
      exact (show -g x ≤ B+48*L+1 by linarith only [h₁,h₂,(hDrift x hx).1])
    · intro x hx hB
      have h₁ := (abs_le.mp hB).2
      have h₂ := (abs_le.mp (hD x hx).1).1
      change B+48*L+1+d ≤ -g x
      dsimp only [d]
      rw [abs_of_neg (lt_of_not_ge hj)]
      linarith only [h₁,h₂,(hDrift x hx).2]


/-- The cutoff equals one on a band of the actual moving scale and is
locally zero outside its fixed enlargement. -/
theorem MovingHeatLevel.smooth_mask {n : ℕ} (V : MovingHeatLevel n)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ V.limit)
    {B : ℝ} (hB : 0 ≤ B) (j : ℝ) :
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |V.level t x-j| ≤ B → χ x = 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → B+3 < |V.level t x-j| → χ =ᶠ[𝓝 x] 0) := by
  obtain ⟨g,hg,hJ⟩ := V.approx t ht htU
  let a := j
  let c₁ := a-B-2
  let c₂ := a+B+2
  let χ x := Real.smoothTransition (g x-c₁)*Real.smoothTransition (c₂-g x)
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (hg.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub hg))
  refine ⟨χ,hχ,fun x => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),?_⟩,?_,?_⟩
  · exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)
  · intro x hx hxB
    have h₁ := abs_le.mp hxB
    have h₂ := abs_le.mp (hJ x hx).1
    have hx₁ : 1 ≤ g x-c₁ := by
      dsimp only [c₁,a]
      linarith only [h₁.1,h₂.2]
    have hx₂ : 1 ≤ c₂-g x := by
      dsimp only [c₂,a]
      linarith only [h₁.2,h₂.1]
    simp only [χ,Real.smoothTransition.one_of_one_le hx₁,Real.smoothTransition.one_of_one_le hx₂,one_mul]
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
