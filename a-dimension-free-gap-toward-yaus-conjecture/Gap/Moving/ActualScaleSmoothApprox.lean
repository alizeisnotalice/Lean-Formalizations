module

public import Gap.Moving.SmoothTimeAverageApprox
public import Gap.Moving.ActualSpatialFormula

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace YauGap.Moving

/-- The actual moving scale has uniform value, gradient and Laplacian
approximants from its own positive-time smooth heat weights. -/
theorem actual_scale_smooth_approx {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {δ : ℝ} (hδ : 0 < δ) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q) t
    ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |v x-f x| ≤ δ ∧ ‖gradS v x-gradS f x‖ ≤ δ ∧ |lapS v x-lapS f x| ≤ δ := by
  dsimp only
  rw [actual_spatial_scale_formula hn p h (b := b) hs hε hM u q hq hu ht htU]
  have hJ := actual_cutoff_spatial_jets hn p h (b := b) hs hε hM u q hq hu ht
  exact exists_smooth_time_average_jet_approx htU hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2
    (show 0 < 96*t^96 by positivity) _ hδ

end YauGap.Moving
