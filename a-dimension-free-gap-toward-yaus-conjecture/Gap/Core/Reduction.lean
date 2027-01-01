module

public import Gap.Core.Representatives
public import Gap.Geometry.HypersurfaceReduction

/-! # Uniform reduction with no loss in the constant -/

@[expose] public noncomputable section
open MeasureTheory
open scoped ContDiff

namespace YauGap

/-- At each fixed real gain, the smooth part of the stress assertion is
equivalent to the conjunction of the full stress and hypersurface estimates. -/
theorem shared_bound_iff (c : ℝ) :
    SmoothBound c ↔
      SmoothBound c ∧ CompletedBound c ∧
        ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)), Hypersurface M →
          ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧ (1 / 2 + c) * (n : ℝ) ≤ l := by
  exact ⟨fun h => ⟨h, extend_smooth_bound c h,
    fun _ hn _ hM => Geometry.hypersurface_bound_of_smoothBound h hn hM⟩, And.left⟩

end YauGap
