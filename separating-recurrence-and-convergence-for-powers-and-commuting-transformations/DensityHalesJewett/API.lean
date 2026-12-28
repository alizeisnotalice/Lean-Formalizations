module
public import DensityHalesJewett.Corollaries
public import Mathlib.Data.Finset.Density

@[expose] public section
/-! # Public finite-set interface

The density Hales–Jewett theorem in terms of mathlib's combinatorial lines and
`Finset.dens`. The ambient coordinate type need not be an initial segment of the
natural numbers. The proof uses the extremal-density induction of this library.
-/

namespace Combinatorics.Line

open DensityHalesJewett

/-- The density Hales–Jewett theorem, in cardinality form. For a finite nonempty
alphabet and a positive density, every sufficiently large finite coordinate type
has the property that any set of words of at least that density contains a line. -/
theorem exists_in_high_dimension_of_card_mul_le (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], N ≤ Fintype.card ι →
      ∀ A : Finset (ι → α), δ * (Fintype.card (ι → α) : ℝ) ≤ A.card →
        ∃ L : Line α ι, ∀ a, L a ∈ A := by
  classical
  obtain ⟨N, hN⟩ := densityHalesJewett_of_fintype α δ hδ
  refine ⟨N, ?_⟩
  intro ι _ _ hι A hA
  apply hN hι (↑A : Set (Word α ι))
  have hden : δ ≤ density (↑A : Set (Word α ι)) := by
    change δ ≤ prob (fun w : Word α ι => w ∈ A)
    rw [prob_eq_card]
    have hp : (0 : ℝ) < Fintype.card (Word α ι) := by exact_mod_cast Fintype.card_pos
    simpa using (le_div_iff₀ hp).2 hA
  exact hden.trans (density_fintype_irrel _ _ _).le

/-- The density Hales–Jewett theorem formulated using mathlib's `Finset.dens`. -/
theorem exists_in_high_dimension_of_dens_le (α : Type*) [Fintype α] [Nonempty α]
    (δ : ℚ≥0) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], N ≤ Fintype.card ι →
      ∀ A : Finset (ι → α), δ ≤ A.dens → ∃ L : Line α ι, ∀ a, L a ∈ A := by
  have hδ' : 0 < (δ : ℝ) := by exact_mod_cast hδ
  obtain ⟨N, hN⟩ := exists_in_high_dimension_of_card_mul_le α (δ : ℝ) hδ'
  refine ⟨N, ?_⟩
  intro ι _ _ hι A hA
  apply hN hι A
  have hp : (0 : ℝ) < Fintype.card (ι → α) := by exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hp).1
  have hc : (δ : ℝ) ≤ (A.dens : ℝ) := by exact_mod_cast hA
  simpa [Finset.dens] using hc

end Combinatorics.Line
