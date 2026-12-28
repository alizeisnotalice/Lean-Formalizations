module
public import R529.OrthogonalBlockGeometry

@[expose] public section
namespace R529
open MeasureTheory Set Finset Metric Matrix
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n k:ℕ}

def unitBallVolume (n:ℕ):ℝ≥0∞:=volume (closedBall (0:Space n) 1)
lemma unitBallVolume_pos (n:ℕ):0<unitBallVolume n:=measure_closedBall_pos _ _ zero_lt_one
lemma unitBallVolume_finite (n:ℕ):unitBallVolume n<∞:=measure_closedBall_lt_top

lemma subspace_unitBallVolume (E:Plane n k):
    volume (closedBall (0:E.val) 1)=unitBallVolume k:=by
  let b:=planeBasis E
  have H:=b.repr.measurePreserving
  have he:(b.repr ⁻¹' closedBall (0:Space k) 1)=closedBall (0:E.val) 1:=by
    ext z
    simp [Metric.mem_closedBall,dist_zero_right]
  unfold unitBallVolume
  have hm:MeasurableSet (closedBall (0:Space k) 1):=measurableSet_closedBall
  rw [←H.measure_preimage hm.nullMeasurableSet,he]

def ellipsoid (T:Space n≃ₗ[ℝ] Space n):Set (Space n):=T '' closedBall 0 1
lemma ellipsoid_compact (T:Space n≃ₗ[ℝ] Space n):IsCompact (ellipsoid T):=
  (isCompact_closedBall (0:Space n) 1).image T.toContinuousLinearEquiv.continuous

lemma ellipsoid_volume (T:Space n≃ₗ[ℝ] Space n):
    volume (ellipsoid T)=ENNReal.ofReal T.toLinearMap.normDet*unitBallVolume n:=by
  have H:=LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume T.toLinearMap (closedBall 0 1)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at H
  exact H

def projectComplement (E:Plane n k):Space n→L[ℝ](complementPlane E).val:=E.valᗮ.orthogonalProjectionOnto

lemma projectComplement_ellipsoid_image (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    projectComplement E '' ellipsoid T=(projectedComplementMap T E) '' closedBall 0 1:=by
  let W:=inversePlane T E
  ext y
  constructor
  · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
    let w:W.valᗮ:=W.valᗮ.orthogonalProjectionOnto z
    have hw:‖w‖≤‖z‖:=W.valᗮ.norm_orthogonalProjectionOnto_apply_le z
    have hwB:w∈closedBall 0 1:=by rw [mem_closedBall,dist_zero_right] at hz ⊢;exact hw.trans hz
    refine ⟨w,hwB,?_⟩
    have hsplit:W.val.starProjection z+w.val=z:=W.val.starProjection_add_starProjection_orthogonal z
    have hW:W.val.starProjection z∈W.val:=W.val.starProjection_apply_mem _
    have hT:T (W.val.starProjection z)∈E.val:=by
      rcases hW with ⟨r,hr,he⟩
      rw [←he]
      change T (T.symm r)∈E.val
      rw [T.apply_symm_apply]
      exact hr
    have hzero:projectComplement E (T (W.val.starProjection z))=0:=
      E.valᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (E.val.le_orthogonal_orthogonal hT)
    change projectComplement E (T w.val)=projectComplement E (T z)
    rw [←hsplit,map_add,map_add,hzero,zero_add]
  · rintro ⟨w,hw,rfl⟩
    exact ⟨T w.val,⟨w.val,hw,rfl⟩,rfl⟩

theorem projectComplement_ellipsoid_volume (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    volume (projectComplement E '' ellipsoid T)=
      ENNReal.ofReal (T.toLinearMap.normDet*inverseStretch T E)*unitBallVolume (n-k):=by
  rw [projectComplement_ellipsoid_image]
  have H:=LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (projectedComplementMap T E) (closedBall 0 1)
  have hdim:Module.finrank ℝ (complementPlane (inversePlane T E)).val=
      Module.finrank ℝ (complementPlane E).val:=(complementPlane (inversePlane T E)).property.trans (complementPlane E).property.symm
  rw [hdim,InnerProductSpace.euclideanHausdorffMeasure_eq_volume,subspace_unitBallVolume,
      projectedComplementMap_normDet] at H
  exact H

lemma matrixSpaceEquiv_normDet (T:Matrix (Fin n) (Fin n) ℝ)(hT:IsUnit T):
    (matrixSpaceEquiv T hT).toLinearMap.normDet=|T.det|:=by
  rw [(matrixSpaceEquiv T hT).toLinearMap.normDet_eq_norm_det_toMatrix
    (EuclideanSpace.basisFun (Fin n) ℝ) (EuclideanSpace.basisFun (Fin n) ℝ)]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_inner]
  change (matrixSpaceEquiv T hT ((EuclideanSpace.basisFun (Fin n) ℝ) j)) i=T i j
  rw [matrixSpaceEquiv_apply]
  rw [EuclideanSpace.basisFun_apply]
  change (R450.matCLM T (coordinateUnit j)) i=T i j
  rw [R450.matCLM_mulVec]
  simp [Matrix.mulVec,dotProduct,coordinateUnit,Pi.single_apply]

end
end R529
