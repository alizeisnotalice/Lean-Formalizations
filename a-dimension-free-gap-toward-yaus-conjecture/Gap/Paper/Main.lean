module
public import Gap.Recovery.ActualRecoveryComplete
public import Gap.Paper.Selection
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace YauGap

/-- The dimension-free gain is obtained from the actual selected-response contradiction.
The witness precedes every dimension, stress, test and hypersurface. -/
theorem common_gap :
    ∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c ∧
      ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
        ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l := by
  apply Paper.full_iff_no_selected.mpr
  rintro ⟨u,_,⟨r⟩⟩
  exact Recovery.actual_no_common_selected_response u r

/-- Theorem 1.1, with a single positive witness before all dimensions. -/
theorem dimension_free_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)),
      Hypersurface M → ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧
        (1 / 2 + c) * (n : ℝ) ≤ l := by
  obtain ⟨c,hc,_,_,h⟩:=common_gap
  exact ⟨c,hc,h⟩

/-- Theorem 1.2, singular stationary stresses and completion. -/
theorem stationary_stress_gap :
    ∃ c : ℝ, 0 < c ∧ SmoothBound c ∧ CompletedBound c := by
  obtain ⟨c,hc,h₁,h₂,_⟩:=common_gap
  exact ⟨c,hc,h₁,h₂⟩

end YauGap
