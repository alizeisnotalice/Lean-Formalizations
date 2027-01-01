module

public import Gap.Angular.BivectorGeometry
public import Mathlib.Analysis.InnerProductSpace.Trace

open TensorProduct InnerProductSpace
open scoped RealInnerProductSpace

@[expose] public section

namespace YauGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type*} [Fintype ι]

/-- Hilbert tensor coordinates of an endomorphism in an orthonormal basis. -/
noncomputable def tensorCoordinates (b : OrthonormalBasis ι ℝ H)
    (T : H →L[ℝ] H) : H ⊗[ℝ] H :=
  ∑ i, b i ⊗ₜ[ℝ] T (b i)

theorem tensorCoordinates_add (b : OrthonormalBasis ι ℝ H) (S T : H →L[ℝ] H) :
    tensorCoordinates b (S + T) = tensorCoordinates b S + tensorCoordinates b T := by
  change (∑ i, b i ⊗ₜ[ℝ] (S (b i) + T (b i))) = _
  simp only [tensorCoordinates, tmul_add, Finset.sum_add_distrib]

theorem tensorCoordinates_smul (b : OrthonormalBasis ι ℝ H) (c : ℝ) (T : H →L[ℝ] H) :
    tensorCoordinates b (c • T) = c • tensorCoordinates b T := by
  change (∑ i, b i ⊗ₜ[ℝ] (c • T (b i))) = _
  simp only [tensorCoordinates, tmul_smul, Finset.smul_sum]

theorem tensorCoordinates_rankOne (b : OrthonormalBasis ι ℝ H) (u v : H) :
    tensorCoordinates b (rankOne ℝ u v) = v ⊗ₜ[ℝ] u := by
  calc
    _ = (∑ i, ⟪b i, v⟫ • b i) ⊗ₜ[ℝ] u := by
      simp only [tensorCoordinates, rankOne_apply, TensorProduct.sum_tmul, smul_tmul, tmul_smul,
        real_inner_comm v]
    _ = _ := by rw [b.sum_repr']

theorem inner_tensorCoordinates (b : OrthonormalBasis ι ℝ H) (S T : H →L[ℝ] H) :
    ⟪tensorCoordinates b S, tensorCoordinates b T⟫ = ∑ i, ⟪S (b i), T (b i)⟫ := by
  classical
  simp only [tensorCoordinates, sum_inner, inner_sum, TensorProduct.inner_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_mul]
  · intro j _ hji
    rw [b.orthonormal.inner_eq_zero hji, zero_mul]
  · simp

/-- Tensor action of an orthogonal map on the two slots. -/
noncomputable def tensorRotation (g : H ≃ₗᵢ[ℝ] H) :
    H ⊗[ℝ] H →ₗᵢ[ℝ] H ⊗[ℝ] H :=
  TensorProduct.mapIsometry g.toLinearIsometry g.toLinearIsometry

theorem tensorRotation_bivector (g : H ≃ₗᵢ[ℝ] H) (x v : H) :
    tensorRotation g (bivector x v) = bivector (g x) (g v) := by
  simp [tensorRotation, bivector]

theorem tensorRotation_lineTensor (g : H ≃ₗᵢ[ℝ] H) (u : H) :
    tensorRotation g (lineTensor u) = lineTensor (g u) := by
  simp [tensorRotation, lineTensor]

end YauGap
