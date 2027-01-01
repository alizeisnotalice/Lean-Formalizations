module

public import Gap.Geometry.TensorHeatTangent

/-! # The round stabilizer Casimir on tangent vectors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

section

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [Fintype ι] [DecidableEq ι]

theorem sum_planeKilling_square_orthonormal (b : OrthonormalBasis ι ℝ H) :
    (∑ i, ∑ j, planeKilling (b i) (b j) * planeKilling (b i) (b j)) =
      (2*(1-(Fintype.card ι : ℝ))) • (1 : H →L[ℝ] H) := by
  classical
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
  simp only [map_smul, map_sum, hMul, hOne, hk, neg_mul_neg]
  exact sum_planeSkew_square

end

variable {n : ℕ}

theorem sum_planeKilling_square_round (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) :
    (∑ i, ∑ j, planeKilling (b i : Amb n) (b j : Amb n) * planeKilling (b i : Amb n) (b j : Amb n)) =
      (-2*(n : ℝ)) • proj x := by
  have he := congrArg (liftRoundTangentEnd x) (sum_planeKilling_square_orthonormal b)
  simp only [map_smul, map_sum, liftRoundTangentEnd_map_mul, liftRoundTangentEnd_planeKilling,
    liftRoundTangentEnd_one hn hx, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at he
  rw [he]
  congr 1
  ring

end YauGap.Geometry
