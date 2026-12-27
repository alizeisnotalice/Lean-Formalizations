module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

/-!
The finite Gram programme in the manuscript has two logically separate
parts. Positivity of the finite Gram matrix identifies feasible points with
restrictions of vectors in the unit ball. The results below formalise the
second part: a certified finite programme gives a quantitative phase
retrieval statement for every pair of admissible signals.
-/

namespace R551

variable {E : Type*} [NormedAddCommGroup E]

/-- The first `N` magnitude observations agree up to `τ`. -/
def ObservationCompatible (sample : Nat → E → ℂ) (N : Nat) (τ : ℝ)
    (x y : E) : Prop :=
  ∀ j < N, ‖‖sample j x‖ - ‖sample j y‖‖ ≤ τ

/-- A common unimodular phase makes the first `m` coordinates `δ`-close. -/
def CoordinatePhaseClose (coordinate : Nat → E → ℂ) (m : Nat) (δ : ℝ)
    (x y : E) : Prop :=
  ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ j < m, ‖coordinate j x - z * coordinate j y‖ ≤ δ

/-- A bound produced by the finite Gram optimisation. -/
def GramProgrammeBound (sample coordinate : Nat → E → ℂ) (m N : Nat)
    (τ D : ℝ) : Prop :=
  ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ObservationCompatible sample N τ x y →
    CoordinatePhaseClose coordinate m D x y

/-- A Gram programme bound applies to every feasible pair in the unit ball. -/
theorem gram_bound_sound
    {sample coordinate : Nat → E → ℂ} {m N : Nat} {τ D : ℝ}
    (h : GramProgrammeBound sample coordinate m N τ D)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hobs : ObservationCompatible sample N τ x y) :
    CoordinatePhaseClose coordinate m D x y :=
  h hx hy hobs

/-- Exact equality of the first `N` magnitudes is feasible at every
nonnegative tolerance. -/
theorem exact_magnitudes_compatible
    {sample : Nat → E → ℂ} {N : Nat} {τ : ℝ} (hτ : 0 ≤ τ)
    {x y : E} (h : ∀ j < N, ‖sample j x‖ = ‖sample j y‖) :
    ObservationCompatible sample N τ x y := by
  intro j hj
  rw [h j hj]
  simpa using hτ

/-- The finite-observation conclusion used in Theorem `gramtheorem`. -/
theorem gram_bound_controls_equal_data
    {sample coordinate : Nat → E → ℂ} {m N : Nat} {τ D : ℝ}
    (hτ : 0 ≤ τ) (hgram : GramProgrammeBound sample coordinate m N τ D)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (heq : ∀ j < N, ‖sample j x‖ = ‖sample j y‖) :
    CoordinatePhaseClose coordinate m D x y := by
  apply gram_bound_sound hgram hx hy
  exact exact_magnitudes_compatible hτ heq

/-- The manuscript's quantified finite-certificate condition. -/
def QuantifiedGramHierarchy (sample coordinate : Nat → E → ℂ) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N : Nat, m ≤ N ∧
    GramProgrammeBound sample coordinate m N (1 / (N : ℝ)) (1 / (m : ℝ))

/-- Every level of a quantified hierarchy supplies its low-coordinate
phase estimate for exact data. -/
theorem quantified_hierarchy_controls_level
    {sample coordinate : Nat → E → ℂ}
    (h : QuantifiedGramHierarchy sample coordinate) {m : Nat} (hm : 0 < m)
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (heq : ∀ j : Nat, ‖sample j x‖ = ‖sample j y‖) :
    ∃ N : Nat, m ≤ N ∧
      CoordinatePhaseClose coordinate m (1 / (m : ℝ)) x y := by
  obtain ⟨N, hmN, hN⟩ := h m hm
  refine ⟨N, hmN, ?_⟩
  apply gram_bound_controls_equal_data (show 0 ≤ 1 / (N : ℝ) by positivity) hN hx hy
  intro j hj
  exact heq j

end R551
