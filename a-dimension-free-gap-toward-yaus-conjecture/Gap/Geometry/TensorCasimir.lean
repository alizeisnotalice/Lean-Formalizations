module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

/-! # The stabilizer rotation Casimir on symmetric two-tensors -/

@[expose] public noncomputable section

open scoped Matrix

namespace YauGap.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Infinitesimal rotation in a coordinate plane. -/
def planeSkew (i j : ι) : Matrix ι ι ℝ := Matrix.single i j 1 - Matrix.single j i 1

private theorem sum_diagonal_product (f : ι → ℝ) :
    (∑ i : ι, ∑ j : ι, Matrix.single i i (f j)) = (∑ j, f j) • (1 : Matrix ι ι ℝ) := by
  rw [Finset.sum_comm]
  simp only [Matrix.sum_single_eq_diagonal]
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases e : i = j <;> simp [e, smul_eq_mul]

theorem sum_planeSkew_square :
    (∑ i : ι, ∑ j : ι, planeSkew i j * planeSkew i j) =
      (2 * (1 - Fintype.card ι) : ℝ) • (1 : Matrix ι ι ℝ) := by
  have he (i j : ι) :
      planeSkew i j * planeSkew i j =
        ((if i = j then (2 : ℝ) else 0) • Matrix.single i i 1) -
          Matrix.single i i 1 - Matrix.single j j 1 := by
    by_cases h : i = j
    · subst j
      simp [planeSkew, two_smul]
    · rw [planeSkew, sub_mul, mul_sub, mul_sub,
        Matrix.single_mul_single_of_ne (1 : ℝ) i j i (Ne.symm h) 1,
        Matrix.single_mul_single_of_ne (1 : ℝ) j i j h 1]
      simp [h]
  simp_rw [he, Finset.sum_sub_distrib]
  have h1 :
      (∑ i : ι, ∑ j : ι, (if i = j then (2 : ℝ) else 0) • Matrix.single i i 1) =
        (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
    simp_rw [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.smul_sum, Matrix.sum_single_one]
  have h2 : (∑ i : ι, ∑ _j : ι, Matrix.single i i 1) =
      (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) := by simpa using (sum_diagonal_product (fun _ : ι => (1 : ℝ)))
  have h3 : (∑ _i : ι, ∑ j : ι, Matrix.single j j 1) =
      (Fintype.card ι : ℝ) • (1 : Matrix ι ι ℝ) := by rw [Finset.sum_comm, h2]
  rw [h1, h2, h3, ← sub_smul, ← sub_smul]
  congr 1
  ring

theorem sum_planeSkew_sandwich (T : Matrix ι ι ℝ) :
    (∑ i : ι, ∑ j : ι, planeSkew i j * T * planeSkew i j) =
      (2 : ℝ) • (T.transpose - T.trace • (1 : Matrix ι ι ℝ)) := by
  have he (i j : ι) :
      planeSkew i j * T * planeSkew i j =
        Matrix.single i j (T j i) - Matrix.single i i (T j j) -
          (Matrix.single j j (T i i) - Matrix.single j i (T i j)) := by
    simp only [planeSkew, sub_mul, mul_sub, Matrix.single_mul_mul_single, one_mul, mul_one]
    abel
  simp_rw [he, Finset.sum_sub_distrib]
  have h1 : (∑ i : ι, ∑ j : ι, Matrix.single i j (T j i)) = T.transpose :=
    Matrix.sum_sum_single T.transpose
  have h2 : (∑ i : ι, ∑ j : ι, Matrix.single i i (T j j)) = T.trace • (1 : Matrix ι ι ℝ) :=
    sum_diagonal_product _
  have h3 : (∑ i : ι, ∑ j : ι, Matrix.single j j (T i i)) = T.trace • (1 : Matrix ι ι ℝ) := by
    rw [Finset.sum_comm, h2]
  have h4 : (∑ i : ι, ∑ j : ι, Matrix.single j i (T i j)) = T.transpose := by
    rw [Finset.sum_comm, h1]
  rw [h1, h2, h3, h4, two_smul]
  abel

/-- The ordered sum of double commutators is twice the stabilizer generator.
The operator on symmetric tensors therefore has the spherical correction
`2 (tr(T) I - m T)` before the inverse radius-squared factor. -/
theorem stabilizer_double_commutator (T : Matrix ι ι ℝ) (hT : T.transpose = T) :
    (1 / 2 : ℝ) • (∑ i : ι, ∑ j : ι,
      (planeSkew i j * (planeSkew i j * T - T * planeSkew i j) -
        (planeSkew i j * T - T * planeSkew i j) * planeSkew i j)) =
      (2 : ℝ) • (T.trace • (1 : Matrix ι ι ℝ) - (Fintype.card ι : ℝ) • T) := by
  have he (J : Matrix ι ι ℝ) :
      J * (J * T - T * J) - (J * T - T * J) * J =
        (J * J) * T - (J * T * J + J * T * J) + T * (J * J) := by noncomm_ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_planeSkew_square, sum_planeSkew_sandwich, hT]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  ring

end YauGap.Geometry
