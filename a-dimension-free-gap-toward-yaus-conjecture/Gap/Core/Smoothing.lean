module
public import Gap.Core.Smoothing.Limits
public import Gap.Core.Reduction

/-! # The smooth positive reduction and exact all-dimensions obstruction -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace YauGap

/-- Approximation does not spend any part of the asserted gap. -/
theorem regular_iff_smooth (c : ℝ) : RegularBound c ↔ SmoothBound c := by
  constructor
  · intro h n hn τ A hA v hv
    have hn' : 0 < n := by omega
    exact le_of_tendsto_of_tendsto'
      ((Smoothing.variance_limit hn' hA hv.continuous).const_mul _)
      (Smoothing.energy_limit hn' hA hv)
      (fun k => h n hn _ _ (Smoothing.approxPair hn' hA k) _ hv)
  · intro h n hn ρ A hp v hv
    exact h n hn _ _ hp.2.2.1 v hv

theorem regular_iff_full (c : ℝ) :
    RegularBound c ↔ SmoothBound c ∧ CompletedBound c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l :=
  (regular_iff_smooth c).trans (shared_bound_iff c)

/-- This unconditional equivalence retains the order ∃c ∀n. A bad sequence can
change the dimension, density, stress and common test at every step. -/
theorem full_iff_no_bad_sequence :
    (∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l) ↔
      ¬ ∃ u : ℕ → Input, ∀ i, (u i).cost < 1/2 + 1 / ((i : ℝ) + 1) := by
  rw [← regular_gap_iff_no_bad_sequence]
  exact exists_congr (fun c => and_congr_right (fun _ => (regular_iff_full c).symm))

end YauGap
