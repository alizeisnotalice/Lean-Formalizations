module
public import Gap.Core.Smoothing
public import Gap.Geometry.HalfBound
public import Gap.Geometry.CorrectedClassicalDivergence

/-! # The half bound for every stationary law and the exact endpoint obstruction -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace YauGap

/-- No smoothness of the law or the field, and no uniform ellipticity. -/
theorem stress_half_bound :
    ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n), IsStress τ A →
      ∀ v : Amb n → ℝ, ContDiff ℝ ∞ v → variance τ v / 2 ≤ energy τ A v := by
  intro n hn τ A h v hv
  have hm := (regular_iff_smooth 0).mp Geometry.regularHalfBound n hn τ A h v hv
  linarith

theorem completed_half_bound : CompletedBound 0 :=
  ((regular_iff_full 0).mp Geometry.regularHalfBound).2.1

theorem hypersurface_half_bound (n : ℕ) (hn : 2 ≤ n) (M : Set (E (n + 2))) (h : Hypersurface M) :
    ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (n : ℝ) / 2 ≤ l := by
  obtain ⟨l,hl,he⟩ := ((regular_iff_full 0).mp Geometry.regularHalfBound).2.2 n hn M h
  exact ⟨l,hl,by linarith⟩

/-- The obstruction is a sequence of *actual* smooth positive stationary
probabilities with one common centered test per input. Dimensions may vary. -/
theorem full_iff_no_endpoint :
    (∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l) ↔
      ¬ ∃ u : ℕ → Input, Tendsto (fun i => (u i).cost) atTop (𝓝 (1/2)) := by
  rw [← regular_gap_iff_no_endpoint Geometry.regularHalfBound]
  exact exists_congr (fun c => and_congr_right (fun _ => (regular_iff_full c).symm))

end YauGap
