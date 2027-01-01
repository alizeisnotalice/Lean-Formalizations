module

public import Gap.Angular.CoordinateRotation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.BigOperators.Ring.Finset

open InnerProductSpace
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coefficients of the ordered tensor power of a real matrix. The row
and column labels each consist of one index for every tensor factor. -/
noncomputable def orderedTensorPower (k : ℕ) (A : Matrix ι ι ℝ) :
    Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  fun a b ↦ ∏ j, A (a j) (b j)

theorem orderedTensorPower_mul (k : ℕ) (A B : Matrix ι ι ℝ) :
    orderedTensorPower k (A * B) = orderedTensorPower k A * orderedTensorPower k B := by
  ext a b
  simp only [orderedTensorPower, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun j u ↦ A (a j) u * B u (b j))

theorem orderedTensorPower_one (k : ℕ) :
    orderedTensorPower k (1 : Matrix ι ι ℝ) = 1 := by
  classical
  ext a b
  by_cases h : a = b
  · subst b
    simp [orderedTensorPower]
  · have hi : ∃ j, a j ≠ b j := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    obtain ⟨j, hj⟩ := hi
    rw [Matrix.one_apply, ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem orderedTensorPower_transpose (k : ℕ) (A : Matrix ι ι ℝ) :
    orderedTensorPower k A.transpose = (orderedTensorPower k A).transpose := rfl

noncomputable def orderedTensorPowerHom (k : ℕ) :
    Matrix ι ι ℝ →* Matrix (Fin k → ι) (Fin k → ι) ℝ where
  toFun := orderedTensorPower k
  map_one' := orderedTensorPower_one k
  map_mul' := orderedTensorPower_mul k

theorem continuous_orderedTensorPower (k : ℕ) :
    Continuous (orderedTensorPower (ι := ι) k) := by
  apply continuous_matrix
  intro a b
  exact continuous_finsetProd _ fun j _ ↦ continuous_id.matrix_elem _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [CompleteSpace H]

/-- Matrix of a genuine orthogonal transformation in the chosen ambient
orthonormal basis. -/
noncomputable def rotationMatrixHom (b : OrthonormalBasis ι ℝ H) :
    unitary (H →L[ℝ] H) →* Matrix ι ι ℝ where
  toFun g := LinearMap.toMatrix b.toBasis b.toBasis g.val.toLinearMap
  map_one' := by simp
  map_mul' g h := by
    change LinearMap.toMatrix b.toBasis b.toBasis (g.val.toLinearMap * h.val.toLinearMap) = _
    exact map_mul (LinearMap.toMatrixAlgEquiv b.toBasis) _ _

theorem rotationMatrixHom_apply (b : OrthonormalBasis ι ℝ H) (g : unitary (H →L[ℝ] H))
    (i j : ι) : rotationMatrixHom b g i j = ⟪b i, g.val (b j)⟫ := by
  rw [rotationMatrixHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply, ← b.repr_apply_apply]
  rfl

theorem continuous_rotationMatrixHom (b : OrthonormalBasis ι ℝ H) :
    Continuous (rotationMatrixHom b) := by
  apply continuous_matrix
  intro i j
  simp only [rotationMatrixHom_apply]
  exact continuous_const.inner ((ContinuousLinearMap.apply ℝ H (b j)).continuous.comp continuous_subtypeVal)

/-- Finite matrix representation carrying all coordinate moments of degree
`k` of the rotation probability. -/
noncomputable def rotationMomentRepresentation (b : OrthonormalBasis ι ℝ H) (k : ℕ) :
    unitary (H →L[ℝ] H) →* Matrix (Fin k → ι) (Fin k → ι) ℝ :=
  (orderedTensorPowerHom k).comp (rotationMatrixHom b)

theorem continuous_rotationMomentRepresentation (b : OrthonormalBasis ι ℝ H) (k : ℕ) :
    Continuous (rotationMomentRepresentation b k) :=
  (continuous_orderedTensorPower k).comp (continuous_rotationMatrixHom b)

end YauGap
