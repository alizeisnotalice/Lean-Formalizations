module

public import Gap.Geometry.RoundCalculus
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Hilbert–Schmidt pairing for round tangent tensors -/

@[expose] public noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

abbrev TensorCoordinates (n : ℕ) :=
  EuclideanSpace ℝ (Fin (n + 2) × Fin (n + 2))

/-- Coefficient identification with the Hilbert space of square arrays. -/
def tensorCoordinates : End n →ₗ[ℝ] TensorCoordinates n where
  toFun T := WithLp.toLp _ fun ij =>
    let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
    ⟪b ij.2, T (b ij.1)⟫_ℝ
  map_add' S T := by ext ⟨i,j⟩; simp [inner_add_right]
  map_smul' c T := by ext ⟨i,j⟩; simp [real_inner_smul_right]

/-- Squared Hilbert–Schmidt norm. -/
def hsSq (T : End n) : ℝ := ‖tensorCoordinates T‖ ^ 2

/-- The Hilbert–Schmidt pairing with a self-adjoint factor is a trace. -/
theorem tensor_inner_eq_trace (S T : End n)
    (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) :
    ⟪tensorCoordinates S, tensorCoordinates T⟫_ℝ =
      LinearMap.trace ℝ (Amb n) (T.comp S).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  rw [trace_in_orthonormal_basis b, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  change (∑ j, ⟪b j, S (b i)⟫_ℝ * ⟪b j, T (b i)⟫_ℝ) = ⟪b i, T (S (b i))⟫_ℝ
  simp_rw [real_inner_comm (S (b i)) (b _)]
  rw [b.sum_inner_mul_inner, ← hT, real_inner_comm]

theorem tensor_norm_sq_eq_trace (B : End n)
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) :
    hsSq B = LinearMap.trace ℝ (Amb n) (B.comp B).toLinearMap :=
  (real_inner_self_eq_norm_sq _).symm.trans (tensor_inner_eq_trace B B hB)

/-- A positive trace-one tensor of operator bound (b) has squared
Hilbert–Schmidt norm at most (b). -/
theorem hsSq_le_of_pos_trace_one (B : End n) (bnd : ℝ)
    (hB : ∀ u v, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hpos : ∀ u, 0 ≤ ⟪B u, u⟫_ℝ)
    (htrace : LinearMap.trace ℝ (Amb n) B.toLinearMap = 1)
    (hbound : ∀ u, ⟪B u, u⟫_ℝ ≤ bnd * ‖u‖ ^ 2) :
    hsSq B ≤ bnd := by
  have hsym : B.toLinearMap.IsSymmetric := hB
  have hdim : Module.finrank ℝ (Amb n) = n + 2 := by simp
  let b := hsym.eigenvectorBasis hdim
  let eig := hsym.eigenvalues hdim
  have hb (i : Fin (n + 2)) : B (b i) = eig i • b i := hsym.apply_eigenvectorBasis hdim i
  have hd (i : Fin (n + 2)) : ⟪b i, b i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
  have hnonneg (i : Fin (n + 2)) : 0 ≤ eig i := by
    simpa only [hb, real_inner_smul_left, hd, mul_one] using hpos (b i)
  have hsum : (∑ i, eig i) = 1 := by
    rw [trace_in_orthonormal_basis b] at htrace
    simpa only [hb, real_inner_smul_right, hd, mul_one] using htrace
  have hle (i : Fin (n + 2)) : eig i ≤ bnd := by
    simpa only [hb, real_inner_smul_left, hd, mul_one, b.orthonormal.norm_eq_one, one_pow]
      using hbound (b i)
  calc
    hsSq B = ∑ i, ⟪b i, B (B (b i))⟫_ℝ := by
      rw [tensor_norm_sq_eq_trace B hB, trace_in_orthonormal_basis b]
      rfl
    _ ≤ ∑ i, bnd * eig i := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [hb, map_smul, real_inner_smul_right, hd, mul_one]
      exact mul_le_mul_of_nonneg_right (hle i) (hnonneg i)
    _ = bnd := by rw [← Finset.mul_sum, hsum, mul_one]

theorem proj_idempotent (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u : Amb n) :
    proj x (proj x u) = proj x u := by
  rw [proj_apply x (proj x u), real_inner_comm (proj x u), proj_tangent hn hx,
    zero_smul, smul_zero, sub_zero]

theorem complement_symmetric {x : Amb n} {A : Amb n → End n} (h : Admissible x (A x))
    (u v : Amb n) :
    ⟪complement A x u, v⟫_ℝ = ⟪u, complement A x v⟫_ℝ := by
  change ⟪proj x u - A x u, v⟫_ℝ = ⟪u, proj x v - A x v⟫_ℝ
  rw [inner_sub_left, inner_sub_right, proj_inner_swap, h.2.1]

theorem inner_proj_norm (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u : Amb n) :
    ⟪proj x u, u⟫_ℝ = ‖proj x u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← proj_inner_swap, proj_idempotent hn hx]

theorem complement_pos (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A : Amb n → End n} (h : Admissible x (A x)) (u : Amb n) :
    0 ≤ ⟪complement A x u, u⟫_ℝ := by
  have hPA := DFunLike.congr_fun (proj_comp_of_admissible h) u
  have hAP := DFunLike.congr_fun (comp_proj_of_annihilates h.1) u
  have hA' : ⟪A x u, u⟫_ℝ = ⟪A x (proj x u), proj x u⟫_ℝ := by
    change proj x (A x u) = A x u at hPA
    change A x (proj x u) = A x u at hAP
    rw [hAP, ← proj_inner_swap, hPA]
  change 0 ≤ ⟪proj x u - A x u, u⟫_ℝ
  rw [inner_sub_left, inner_proj_norm hn hx, hA']
  exact sub_nonneg.mpr (h.2.2.2.1 _)

theorem complement_hsSq_le_one (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {A : Amb n → End n} (h : Admissible x (A x)) :
    hsSq (complement A x) ≤ 1 := by
  apply hsSq_le_of_pos_trace_one _ _ (complement_symmetric h)
    (complement_pos hn hx h) (trace_complement hn hx h)
  intro u
  have hQ : 0 ≤ ‖u - proj x u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm (proj x u) u, inner_proj_norm hn hx] at hQ
  change ⟪proj x u - A x u, u⟫_ℝ ≤ _
  rw [inner_sub_left, inner_proj_norm hn hx, one_mul]
  linarith [h.2.2.1 u]

end YauGap.Geometry
