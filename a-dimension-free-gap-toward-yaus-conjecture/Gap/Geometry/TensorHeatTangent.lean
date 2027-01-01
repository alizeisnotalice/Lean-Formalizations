module

public import Gap.Geometry.TensorHeatVertical

/-! # The stabilizer contribution on the physical sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Submodule
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- The radius-√n sphere tangent space, realized as the orthogonal
complement of the radial direction. -/
def roundTangent (x : Amb n) : Submodule ℝ (Amb n) := (ℝ ∙ x)ᗮ

theorem roundTangent_proj (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    (roundTangent x).starProjection = proj x := by
  apply ContinuousLinearMap.ext
  intro z
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      ((real_inner_comm (proj x z) x).trans (proj_tangent hn hx z))
  · intro w hw
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    change ⟪z - proj x z,w⟫_ℝ = 0
    rw [proj_apply, sub_sub_cancel]
    simp only [real_inner_smul_left, h, mul_zero]

/-- Extend a tangent endomorphism by zero on the radial line. -/
def liftRoundTangentEnd (x : Amb n) :
    ((roundTangent x) →L[ℝ] (roundTangent x)) →ₗ[ℝ] End n where
  toFun A := (roundTangent x).subtypeL.comp (A.comp (roundTangent x).orthogonalProjectionOnto)
  map_add' := by
    intro A B
    apply ContinuousLinearMap.ext
    intro y
    change (roundTangent x).subtypeL
      (A ((roundTangent x).orthogonalProjectionOnto y) + B ((roundTangent x).orthogonalProjectionOnto y)) = _
    rw [map_add]
    rfl
  map_smul' := by
    intro a A
    apply ContinuousLinearMap.ext
    intro y
    change (roundTangent x).subtypeL (a • A ((roundTangent x).orthogonalProjectionOnto y)) = _
    rw [map_smul]
    rfl

theorem liftRoundTangentEnd_map_mul (x : Amb n)
    (A B : (roundTangent x) →L[ℝ] (roundTangent x)) :
    liftRoundTangentEnd x (A*B) = liftRoundTangentEnd x A * liftRoundTangentEnd x B := by
  apply ContinuousLinearMap.ext
  intro y
  let P := (roundTangent x).orthogonalProjectionOnto
  let I := (roundTangent x).subtypeL
  change I (A (B (P y))) = I (A (P (I (B (P y)))))
  rw [show P (I (B (P y))) = B (P y) from
    (roundTangent x).orthogonalProjectionOnto_mem_subspace_eq_self _]

theorem liftRoundTangentEnd_one (hn : 0 < n) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    liftRoundTangentEnd x (1 : (roundTangent x) →L[ℝ] (roundTangent x)) = proj x :=
  roundTangent_proj hn hx

theorem liftRoundTangentEnd_trace (x : Amb n)
    (A : (roundTangent x) →L[ℝ] (roundTangent x)) :
    LinearMap.trace ℝ (Amb n) (liftRoundTangentEnd x A).toLinearMap =
      LinearMap.trace ℝ (roundTangent x) A.toLinearMap := by
  let P := (roundTangent x).orthogonalProjectionOnto
  let I := (roundTangent x).subtypeL
  have hPI : P.toLinearMap.comp I.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro y
    exact (roundTangent x).orthogonalProjectionOnto_mem_subspace_eq_self y
  change LinearMap.trace ℝ (Amb n) ((I.toLinearMap.comp A.toLinearMap).comp P.toLinearMap) = _
  rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hPI, LinearMap.id_comp]

theorem liftRoundTangentEnd_planeKilling (x : Amb n) (u v : roundTangent x) :
    liftRoundTangentEnd x (planeKilling u v) = planeKilling (u : Amb n) (v : Amb n) := by
  apply ContinuousLinearMap.ext
  intro z
  let P := (roundTangent x).orthogonalProjectionOnto
  let I := (roundTangent x).subtypeL
  change I (planeKilling u v (P z)) = planeKilling (u : Amb n) (v : Amb n) z
  simp only [planeKilling_apply, map_sub, map_smul, P, inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

theorem stabilizer_double_commutator_round (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (b : OrthonormalBasis (Fin (n+1)) ℝ (roundTangent x)) {V : Amb n → End n}
    (hTan : TangentRoundTensor V)
    (hSym : ∀ u v, ⟪u,V x v⟫_ℝ = ⟪v,V x u⟫_ℝ) :
    let K := fun i j => planeKilling (b i : Amb n) (b j : Amb n)
    (1/2 : ℝ) • (∑ i, ∑ j,
      tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x) =
    (2 : ℝ) • ((LinearMap.trace ℝ (Amb n) (V x).toLinearMap) • proj x - ((n : ℝ)+1) • V x) := by
  let P := (roundTangent x).orthogonalProjectionOnto
  let I := (roundTangent x).subtypeL
  let T := P.comp ((V x).comp I)
  have hs (u v : roundTangent x) : ⟪u,T v⟫_ℝ = ⟪v,T u⟫_ℝ := by
    change ⟪u,P (V x (I v))⟫_ℝ = ⟪v,P (V x (I u))⟫_ℝ
    simp only [P,inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hSym _ _
  have hL : liftRoundTangentEnd x T = V x := by
    have hC : I.comp P = proj x := roundTangent_proj hn hx
    have hEq : liftRoundTangentEnd x T = (I.comp P).comp ((V x).comp (I.comp P)) := by
      ext1 y
      rfl
    rw [hEq,hC,tangentRoundTensor_proj hTan hx]
  have hC := congrArg (liftRoundTangentEnd x) (stabilizer_double_commutator_end b T hs)
  dsimp only at hC ⊢
  simp only [map_smul, map_sum, map_sub, liftRoundTangentEnd_map_mul,
    liftRoundTangentEnd_planeKilling, liftRoundTangentEnd_one hn hx, ← liftRoundTangentEnd_trace, hL,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hC
  have hK (i j : Fin (n+1)) : planeKilling (b i : Amb n) (b j : Amb n) x = 0 := by
    have hbi (k : Fin (n+1)) : ⟪(b k : Amb n),x⟫_ℝ = 0 :=
      (real_inner_comm x (b k : Amb n)).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b k).property)
    rw [planeKilling_apply, hbi,hbi,zero_smul,zero_smul,sub_self]
  simp_rw [tensorLieDerivative_stabilizer V (hK _ _)]
  exact hC

end YauGap.Geometry
