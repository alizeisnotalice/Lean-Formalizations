module

public import Gap.Selection.LocalizedActualScale
public import Gap.Selection.LocalizedHeatPlateau

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

/-- The cutoff equals one on a band of the actual moving scale and is
locally zero outside its fixed enlargement. -/
theorem actual_moving_band_smooth_mask {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {B : ℝ} (hB : 0 ≤ B) (j : ℝ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → |Real.log (v x)-Real.log s-j| ≤ B → χ x = 1) ∧
      (∀ x, ‖x‖ = Real.sqrt n → B+3 < |Real.log (v x)-Real.log s-j| → χ =ᶠ[𝓝 x] 0) := by
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  obtain ⟨g,hg,hJ⟩ := actual_scale_log_certificate hn p pair hs hε hb hM u q hq hq₀ hu ht htU zero_lt_one
  let a := Real.log s+j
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
    rcases lt_or_gt_of_ne (show Real.log (v x)-a ≠ 0 by
      intro h
      have he : Real.log (v x)-Real.log s-j = 0 := by dsimp only [a] at h; linarith only [h]
      rw [he,abs_zero] at hxB
      linarith only [hxB,hB]) with hNeg | hPos
    · have hF : g x < c₁ := by
        have h : Real.log (v x)-Real.log s-j < 0 := by dsimp only [a] at hNeg; linarith only [hNeg]
        rw [abs_of_neg h] at hxB
        dsimp only [c₁,a]
        linarith only [hxB,h₂.1]
      have hE : ∀ᶠ y in 𝓝 x, g y < c₁ :=
        hg.continuous.continuousAt.eventually_lt continuousAt_const hF
      filter_upwards [hE] with y hy
      change χ y = 0
      simp only [χ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),zero_mul]
    · have hF : c₂ < g x := by
        have h : 0 ≤ Real.log (v x)-Real.log s-j := by dsimp only [a] at hPos; linarith only [hPos]
        rw [abs_of_nonneg h] at hxB
        dsimp only [c₂,a]
        linarith only [hxB,h₂.2]
      have hE : ∀ᶠ y in 𝓝 x, c₂ < g y :=
        continuousAt_const.eventually_lt hg.continuous.continuousAt hF
      filter_upwards [hE] with y hy
      change χ y = 0
      simp only [χ,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy.le),mul_zero]

end YauGap.Selection
