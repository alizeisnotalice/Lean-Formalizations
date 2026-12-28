module
public import DensityHalesJewett.Construction
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
/-! Finite bounds for packing in a prescribed number of blocks, and the
finite-block proof of the qualitative tiling theorem. -/

namespace DensityHalesJewett
open Combinatorics
noncomputable local instance blockDecEq {X : Type*} : DecidableEq X := Classical.decEq X

/-- Recursive error estimate for the revised block proof. At each step a
pure block incurs error at most `δ`; the remaining mass is at most `1-p`. -/
theorem block_error_recursion {e : ℕ → ℝ} {p δ : ℝ}
    ( _hp : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (h0 : e 0 ≤ 1)
    (hstep : ∀ j, e (j+1) ≤ p * δ + (1-p) * e j) :
    ∀ j, e j ≤ δ + (1-p)^j := by
  intro j
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    calc
      e (j+1) ≤ p * δ + (1-p) * e j := hstep j
      _ ≤ p * δ + (1-p) * (δ + (1-p)^j) := by
        gcongr
      _ = δ + (1-p)^(j+1) := by rw [pow_succ]; ring

/-- Consequently the error can be made arbitrarily small with a fixed
positive probability of a pure block. -/
theorem enough_blocks {e : ℕ → ℝ} {p ε : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (h0 : e 0 ≤ 1)
    (hstep : ∀ j, e (j+1) ≤ p * (ε/2) + (1-p) * e j) : ∃ j, e j ≤ ε := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by linarith)
    (show 1-p < 1 by linarith)
  have hh := block_error_recursion hp.le hp1 (show 0 ≤ ε/2 by linarith) h0 hstep j
  exact ⟨j, by linarith⟩

/-- Iterate the actual packing construction on disjoint blocks of a fixed
size. The final coordinates can have arbitrary length. -/
theorem packing_blocks {η α I : Type} [Fintype α] [Nonempty α] [Fintype I]
    (β : α) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ δ)
    (j : ℕ) (J : Type) [Fintype J] (hj : j * Fintype.card I ≤ Fintype.card J)
    (D : Set (Word (Option α) J)) (hD : Insensitive β D) :
    ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤
      δ + (1 - pureProbability α I)^j := by
  classical
  induction j generalizing J with
  | zero =>
    exact ⟨∅, packing_empty η D, (prob_le_one _).trans (by simp; linarith)⟩
  | succ j ih =>
    rw [Nat.succ_mul] at hj
    have hp : pureProbability α I ≤ 1 := prob_le_one _
    have he := add_nonneg hδ (pow_nonneg (sub_nonneg.mpr hp) j)
    obtain ⟨G,hG,herr⟩ := packing_extend β he hsmall ih J hj D hD
    exact ⟨G,hG,herr.trans (by rw [pow_succ]; ring_nf; rfl)⟩

/-- The qualitative tiling theorem follows directly by choosing enough blocks. -/
theorem insensitive_tiling_by_blocks {η α I : Type} [Fintype α] [Nonempty α]
    [Fintype I] {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ S : Set (Word α I), SubspaceFree η S → density S ≤ ε/2) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J], N ≤ Fintype.card J →
      ∀ (β : α) (D : Set (Word (Option α) J)), Insensitive β D →
      ∃ F, PackingFamily η D F ∧ density (Residual D F) ≤ ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε)
    (show 1 - pureProbability α I < 1 by linarith [pureProbability_pos α I])
  refine ⟨k * Fintype.card I, ?_⟩
  intro J inst hJ β D hD
  obtain ⟨F, hF, herr⟩ := packing_blocks β (half_pos hε).le hsmall k J hJ D hD
  exact ⟨F, hF, herr.trans (by linarith)⟩

end DensityHalesJewett
