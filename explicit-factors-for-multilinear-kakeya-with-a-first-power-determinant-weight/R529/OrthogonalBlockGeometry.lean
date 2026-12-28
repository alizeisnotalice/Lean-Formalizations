module
public import R529.PlaneStretch
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Volume.Measure

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix
open scoped BigOperators Topology InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 500000
variable {n k:ℕ}

lemma plane_dim_le (E:Plane n k):k≤n:=by
  rw [←E.property]
  simpa using (Submodule.finrank_le E.val)

abbrev complementPlane (E:Plane n k):Plane n (n-k):=
  ⟨E.valᗮ,Submodule.finrank_add_finrank_orthogonal' (by
    rw [E.property,Nat.add_sub_of_le (plane_dim_le E)]
    simp)⟩

def pairedBasis (E:Plane n k):OrthonormalBasis (Fin k ⊕ Fin (n-k)) ℝ (Space n):=
  ((planeBasis E).prod (planeBasis (complementPlane E))).map E.val.orthogonalDecomposition.symm

lemma pairedBasis_inl (E:Plane n k)(i:Fin k):pairedBasis E (Sum.inl i)=planeFrame E i:=by
  unfold pairedBasis
  rw [OrthonormalBasis.map_apply,OrthonormalBasis.prod_apply]
  change E.val.orthogonalDecomposition.symm (WithLp.toLp 2 (planeBasis E i,0))=_
  rw [Submodule.orthogonalDecomposition_symm_apply]
  simp [planeFrame]

lemma pairedBasis_inr (E:Plane n k)(i:Fin (n-k)):pairedBasis E (Sum.inr i)=planeFrame (complementPlane E) i:=by
  unfold pairedBasis
  rw [OrthonormalBasis.map_apply,OrthonormalBasis.prod_apply]
  change E.val.orthogonalDecomposition.symm (WithLp.toLp 2 (0,planeBasis (complementPlane E) i))=_
  rw [Submodule.orthogonalDecomposition_symm_apply]
  simp [planeFrame]

def projectedComplementMap (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    (complementPlane (inversePlane T E)).val→ₗ[ℝ](complementPlane E).val:=
  E.valᗮ.orthogonalProjectionOnto.toLinearMap.comp (T.toLinearMap.comp (complementPlane (inversePlane T E)).val.subtype)

lemma projectedComplementMap_apply (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k)(x:(complementPlane (inversePlane T E)).val):
    projectedComplementMap T E x=E.valᗮ.orthogonalProjectionOnto (T x.val):=rfl

lemma T_inverseRestricted_symm_apply (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k)(x:(inversePlane T E).val):
    ((inverseRestricted T E).symm x).val=T x.val:=by
  exact LinearEquiv.submoduleMap_symm_apply T.symm E.val x

lemma normDet_paired_block (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    T.toLinearMap.normDet=(inverseRestricted T E).symm.toLinearMap.normDet*(projectedComplementMap T E).normDet:=by
  let W:=inversePlane T E
  let bW:=pairedBasis W
  let bE:=pairedBasis E
  let M:=T.toLinearMap.toMatrix bW.toBasis bE.toBasis
  let A:Matrix (Fin k) (Fin k) ℝ:=(inverseRestricted T E).symm.toLinearMap.toMatrix (planeBasis W).toBasis (planeBasis E).toBasis
  let D:Matrix (Fin (n-k)) (Fin (n-k)) ℝ:=(projectedComplementMap T E).toMatrix (planeBasis (complementPlane W)).toBasis (planeBasis (complementPlane E)).toBasis
  let B:Matrix (Fin k) (Fin (n-k)) ℝ:=fun i j=>M (Sum.inl i) (Sum.inr j)
  rw [T.toLinearMap.normDet_eq_norm_det_toMatrix bW bE,
    (inverseRestricted T E).symm.toLinearMap.normDet_eq_norm_det_toMatrix (planeBasis W) (planeBasis E),
    (projectedComplementMap T E).normDet_eq_norm_det_toMatrix (planeBasis (complementPlane W)) (planeBasis (complementPlane E))]
  change ‖M.det‖=‖A.det‖*‖D.det‖
  have hM:M=Matrix.fromBlocks A B 0 D:=by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp only [Matrix.fromBlocks_apply₁₁]
      change M (Sum.inl i) (Sum.inl j)=A i j
      dsimp [M,A,bW,bE]
      simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,pairedBasis_inl]
      -- Use the subspace inner product and the inverse restriction identity.
      change inner ℝ (planeFrame E i) (T (planeFrame W j))=inner ℝ (planeBasis E i) ((inverseRestricted T E).symm (planeBasis W j))
      unfold planeFrame
      rw [←T_inverseRestricted_symm_apply T E (planeBasis W j)]
      rfl
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      change M (Sum.inr i) (Sum.inl j)=0
      dsimp [M,bW,bE]
      simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,pairedBasis_inr,pairedBasis_inl]
      change inner ℝ (planeFrame (complementPlane E) i) (T (planeFrame W j))=0
      unfold planeFrame
      rw [←T_inverseRestricted_symm_apply T E (planeBasis W j)]
      have h1:(planeFrame (complementPlane E) i)∈E.valᗮ:=(planeBasis (complementPlane E) i).property
      rw [real_inner_comm]
      exact h1 ((inverseRestricted T E).symm (planeBasis W j)).val ((inverseRestricted T E).symm (planeBasis W j)).property
    · simp only [Matrix.fromBlocks_apply₂₂]
      change M (Sum.inr i) (Sum.inr j)=D i j
      dsimp [M,D,bW,bE]
      simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,pairedBasis_inr]
      rw [projectedComplementMap_apply]
      exact (E.valᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (planeBasis (complementPlane E) i) _).symm
  rw [hM,Matrix.det_fromBlocks_zero₂₁,norm_mul]

lemma normDet_inverseRestricted_mul (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    (inverseRestricted T E).symm.toLinearMap.normDet * inverseStretch T E=1:=by
  unfold inverseStretch
  have hdim:Module.finrank ℝ E.val=Module.finrank ℝ (inversePlane T E).val:=E.property.trans (inversePlane T E).property.symm
  have H:=LinearMap.normDet_comp_of_finrank_eq (inverseRestricted T E).toLinearMap (inverseRestricted T E).symm.toLinearMap hdim
  rw [show (inverseRestricted T E).symm.toLinearMap.comp (inverseRestricted T E).toLinearMap=LinearMap.id by ext; simp,LinearMap.normDet_id] at H
  exact H.symm

theorem projectedComplementMap_normDet (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    (projectedComplementMap T E).normDet=T.toLinearMap.normDet*inverseStretch T E:=by
  rw [normDet_paired_block]
  calc
    _=((inverseRestricted T E).symm.toLinearMap.normDet*inverseStretch T E)*(projectedComplementMap T E).normDet:=by rw [normDet_inverseRestricted_mul,one_mul]
    _=_:=by ring

end
end R529
