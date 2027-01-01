module

public import Gap.Geometry.TensorHeatHorizontalSecond

/-! # The stabilizer contribution on a real Hilbert tangent space -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [DecidableEq ι]

/-- Identifying the finite matrix computation with the exact ordered sum
of double commutators on a Hilbert space. -/
theorem stabilizer_double_commutator_end (b : OrthonormalBasis ι ℝ H) (T : H →L[ℝ] H)
    (hT : ∀ u v, ⟪u,T v⟫_ℝ = ⟪v,T u⟫_ℝ) :
    let K := fun i j => planeKilling (b i) (b j)
    (1/2 : ℝ) • (∑ i, ∑ j,
      ((T * K i j - K i j * T) * K i j - K i j * (T * K i j - K i j * T))) =
    (2 : ℝ) • ((LinearMap.trace ℝ H T.toLinearMap) • (1 : H →L[ℝ] H) - (Fintype.card ι : ℝ) • T) := by
  classical
  dsimp only
  let M : (H →L[ℝ] H) →ₗ[ℝ] Matrix ι ι ℝ :=
    (LinearMap.toMatrixAlgEquiv b.toBasis).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have hM (A : H →L[ℝ] H) (i j : ι) : M A i j = ⟪b i,A (b j)⟫_ℝ := by
    change LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i j = _
    rw [LinearMap.toMatrix_apply]
    exact b.repr_apply_apply _ _
  have hMul (A B : H →L[ℝ] H) : M (A*B) = M A * M B := by
    change LinearMap.toMatrixAlgEquiv b.toBasis (A*B).toLinearMap =
      LinearMap.toMatrixAlgEquiv b.toBasis A.toLinearMap *
        LinearMap.toMatrixAlgEquiv b.toBasis B.toLinearMap
    rw [ContinuousLinearMap.toLinearMap_mul, map_mul]
  have hOne : M (1 : H →L[ℝ] H) = 1 := map_one (LinearMap.toMatrixAlgEquiv b.toBasis)
  have hTr : LinearMap.trace ℝ H T.toLinearMap = (M T).trace :=
    LinearMap.trace_eq_matrix_trace ℝ b.toBasis _
  have hSym : (M T).transpose = M T := by
    ext i j
    rw [Matrix.transpose_apply, hM, hM, hT (b j) (b i)]
  have hk (i j : ι) : M (planeKilling (b i) (b j)) = -planeSkew i j := by
    ext p q
    rw [hM, planeKilling_apply, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have hB (k l : ι) : ⟪b k,b l⟫_ℝ = if k = l then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal k l
    rw [hB,hB,hB,hB]
    simp only [planeSkew, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply]
    have hP (k l : ι) : ((if k = q then 1 else 0) : ℝ) * (if p = l then 1 else 0) =
        if p = l ∧ q = k then 1 else 0 := by
      by_cases hq : q = k <;> by_cases hp : p = l <;> simp [hq,hp,eq_comm]
    rw [hP i j, hP j i]
    have h1 : (p = j ∧ q = i) ↔ (j = p ∧ i = q) :=
      ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩
    have h2 : (p = i ∧ q = j) ↔ (i = p ∧ j = q) :=
      ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩
    simp only [h1,h2,neg_sub]
  have hInj : Function.Injective M := by
    intro U W h
    have hh : U.toLinearMap = W.toLinearMap := (LinearMap.toMatrixAlgEquiv b.toBasis).injective h
    ext1 y
    exact DFunLike.congr_fun hh y
  apply hInj
  simp only [map_smul, map_sum, map_sub, hMul, hOne, hTr, hk]
  have hN (J : Matrix ι ι ℝ) :
      (M T * -J - -J * M T) * -J - -J * (M T * -J - -J * M T) =
        J * (J * M T - M T * J) - (J * M T - M T * J) * J := by noncomm_ring
  simp_rw [hN]
  exact stabilizer_double_commutator (M T) hSym

end

end YauGap.Geometry
