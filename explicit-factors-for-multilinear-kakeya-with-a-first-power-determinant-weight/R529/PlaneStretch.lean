module
public import R529.ProjectedFrames
public import R529.MaxdetNorm
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

@[expose] public section
namespace R529
open MeasureTheory Set Finset Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000
variable {n k:ℕ}

def matrixSpaceEquiv (T:Matrix (Fin n) (Fin n) ℝ)(hT:IsUnit T):Space n ≃ₗ[ℝ] Space n:=
  LinearEquiv.ofLinearMap (R450.matCLM T).toLinearMap (R450.matCLM T⁻¹).toLinearMap
    (by apply LinearMap.ext;intro z;change R450.matCLM T (R450.matCLM T⁻¹ z)=z
        rw [←radial_matCLM_comp,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hT),radial_matCLM_one])
    (by apply LinearMap.ext;intro z;change R450.matCLM T⁻¹ (R450.matCLM T z)=z
        rw [←radial_matCLM_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hT),radial_matCLM_one])

lemma matrixSpaceEquiv_apply (T:Matrix (Fin n) (Fin n) ℝ)(hT:IsUnit T)(x:Space n):
    matrixSpaceEquiv T hT x=R450.matCLM T x:=rfl

def inversePlane (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):Plane n k:=
  ⟨E.val.map T.symm.toLinearMap,(T.symm.finrank_map_eq E.val).trans E.property⟩

def inverseRestricted (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):E.val≃ₗ[ℝ](inversePlane T E).val:=
  T.symm.submoduleMap E.val

def inverseStretch (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):ℝ:=(inverseRestricted T E).toLinearMap.normDet

lemma inverseStretch_pos (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):0 < inverseStretch T E:=by
  unfold inverseStretch
  have hn:(inverseRestricted T E).toLinearMap.normDet≠0:=by
    intro h
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr (inverseRestricted T E).injective)
  exact lt_of_le_of_ne (LinearMap.normDet_nonneg _) hn.symm

def inverseCoordinates (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):Matrix (Fin k) (Fin k) ℝ:=
  (inverseRestricted T E).toLinearMap.toMatrix (planeBasis E).toBasis (planeBasis (inversePlane T E)).toBasis

lemma inverseCoordinates_det (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k):
    |(inverseCoordinates T E).det|=inverseStretch T E:=by
  exact ((inverseRestricted T E).toLinearMap.normDet_eq_norm_det_toMatrix (planeBasis E) (planeBasis (inversePlane T E))).symm

lemma inverseCoordinates_expansion (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k)(j:Fin k):
    T.symm (planeFrame E j)=∑i:Fin k,inverseCoordinates T E i j•planeFrame (inversePlane T E) i:=by
  have H:=((planeBasis (inversePlane T E)).toBasis.sum_repr (inverseRestricted T E (planeBasis E j))).symm
  have hh:=congrArg (fun x:(inversePlane T E).val=>x.val) H
  rw [Submodule.coe_sum] at hh
  simp only [Submodule.coe_smul] at hh
  have he:(inverseRestricted T E (planeBasis E j)).val=T.symm (planeFrame E j):=LinearEquiv.submoduleMap_apply T.symm E.val _
  rw [he] at hh
  refine hh.trans ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [inverseCoordinates,LinearMap.toMatrix_apply,planeFrame,OrthonormalBasis.coe_toBasis]
  rfl

lemma frameEntries_transformed (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k)(u:Fin k→Space n):
    frameEntries u (planeFrame E)=frameEntries (fun i=>T.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (u i))
      (planeFrame (inversePlane T E))*inverseCoordinates T E:=by
  ext i j
  rw [Matrix.mul_apply]
  change inner ℝ (u i) (planeFrame E j)=∑l:Fin k,inner ℝ (T.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (u i))
      (planeFrame (inversePlane T E) l)*inverseCoordinates T E l j
  nth_rw 1 [←T.apply_symm_apply (planeFrame E j)]
  change inner ℝ (u i) (T.toContinuousLinearEquiv.toContinuousLinearMap (T.symm (planeFrame E j)))=_
  rw [←ContinuousLinearMap.adjoint_inner_left,inverseCoordinates_expansion,inner_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [real_inner_smul_right,mul_comm]

theorem projectedDet_stretch (T:Space n≃ₗ[ℝ] Space n)(E:Plane n k)(u:Fin k→Space n):
    projectedDet E u=inverseStretch T E*projectedDet (inversePlane T E)
      (fun i=>T.toContinuousLinearEquiv.toContinuousLinearMap.adjoint (u i)):=by
  rw [projectedDet_frame,frameEntries_transformed,Matrix.det_mul,abs_mul,inverseCoordinates_det,projectedDet_frame,mul_comm]

end
end R529
