module
public import Gap.Paper.Main

@[expose] public noncomputable section

namespace YauGap
section
open MeasureTheory Filter Set
open scoped ContDiff Topology

/- Original numbered environment 1.1: main_hypersurface; actual original source declaration YauGap.dimension_free_gap. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_1_1_main_hypersurface :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)),
      Hypersurface M → ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧
        (1 / 2 + c) * (n : ℝ) ≤ l := by
  first
  | exact YauGap.dimension_free_gap
  | apply YauGap.dimension_free_gap <;> assumption
end
end YauGap

namespace YauGap
section
open MeasureTheory Filter Set
open scoped ContDiff Topology

/- Original numbered environment 1.2: main_stress; actual original source declaration YauGap.stationary_stress_gap. -/
set_option maxHeartbeats 6000000 in
theorem paper_scope_1_2_main_stress :
    ∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c := by
  first
  | exact YauGap.stationary_stress_gap
  | apply YauGap.stationary_stress_gap <;> assumption
end
end YauGap

