module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section
namespace R604
open Polynomial
open scoped Matrix
noncomputable section

/-- The lowest nonzero coefficient of a Gram characteristic polynomial is
exactly the nullity, including singular and rectangular matrices. -/
theorem gram_charpoly_trailingDegree {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (S : Matrix m n ℝ) :
    (Sᵀ * S).charpoly.natTrailingDegree = Fintype.card n - S.rank := by
  classical
  have hG : (Sᵀ * S).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self S
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree',
      ← Polynomial.count_roots, hG.roots_charpoly_eq_eigenvalues]
  rw [Multiset.count_map]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.filter_val, ← Finset.card_def, ← Fintype.card_subtype]
  have hr := hG.rank_eq_card_non_zero_eigs
  rw [Matrix.rank_transpose_mul_self] at hr
  rw [hr]
  simpa only [not_not, eq_comm] using
    Fintype.card_subtype_compl (fun i : n => hG.eigenvalues i ≠ 0)

/-- Equal zero/nonzero coefficient patterns, not equality of values, suffice
to fix the rank of the actual matrix. -/
theorem gram_rank_eq_of_charpoly_zero_pattern {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] (S T : Matrix m n ℝ)
    (h : ∀ k, ((Sᵀ * S).charpoly).coeff k = 0 ↔
      ((Tᵀ * T).charpoly).coeff k = 0) : S.rank = T.rank := by
  have hs : (Sᵀ * S).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have ht : (Tᵀ * T).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hst : (Sᵀ * S).charpoly.natTrailingDegree =
      (Tᵀ * T).charpoly.natTrailingDegree := by
    apply le_antisymm
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      exact (h _).not.mpr (Polynomial.coeff_natTrailingDegree_ne_zero.mpr ht)
    · apply Polynomial.natTrailingDegree_le_of_ne_zero
      exact (h _).not.mp (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hs)
  rw [gram_charpoly_trailingDegree, gram_charpoly_trailingDegree] at hst
  have hS := Matrix.rank_le_card_width S
  have hT := Matrix.rank_le_card_width T
  omega

/-- Characteristic coefficient specialization is exact, with no restriction to
a generic nonsingular fiber. -/
theorem gram_charpoly_specialize {R : Type*} [CommRing R] {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (f : R →+* ℝ) (S : Matrix m n R) (k : ℕ) :
    f (((Sᵀ * S).charpoly).coeff k) =
      ((((S.map f)ᵀ * S.map f).charpoly).coeff k) := by
  rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  rw [Matrix.map_mul, Matrix.transpose_map]

end
end R604
