module

public import YauGap.Definitions

/-! # Exact quantified statement for unit-sphere minimal hypersurfaces -/

@[expose] public noncomputable section

open Set

namespace YauGap

/-- Theorem 1.1. The positive constant precedes both the dimension and the
choice of hypersurface. The spectrum is the classical spectrum for the metric
induced on the actual embedded image in the unit round sphere. -/
def HypersurfaceGap : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ M : Set (E (n + 2)),
    Hypersurface M → ∃ l : ℝ, IsLeast (positiveSpectrum M) l ∧
      ((1 / 2 : ℝ) + c) * (n : ℝ) ≤ l

end YauGap
