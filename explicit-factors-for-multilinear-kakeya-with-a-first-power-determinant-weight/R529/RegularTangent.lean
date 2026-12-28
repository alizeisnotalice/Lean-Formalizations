module
public import R529.ProjectedFrames
public import Mathlib.Analysis.Normed.Ring.Units

@[expose] public section
namespace R529
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {n m k:ℕ}

lemma gram_invertible (D:Space n→L[ℝ] Space m)(hs:Function.Surjective D):
    (D ∘L D.adjoint).IsInvertible:=by
  have hk:(D ∘L D.adjoint).ker=⊥:=by
    rw [ContinuousLinearMap.ker_self_comp_adjoint,←D.orthogonal_range]
    have hr:D.range=⊤:=LinearMap.range_eq_top.mpr hs
    rw [hr,Submodule.top_orthogonal_eq_bot]
  have hr:(D ∘L D.adjoint).range=⊤:=by
    apply LinearMap.range_eq_top.mpr
    exact LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  exact ⟨ContinuousLinearEquiv.ofBijective _ hk hr,
    ContinuousLinearEquiv.coe_ofBijective _ hk hr⟩

lemma gram_invertible_iff (D:Space n→L[ℝ] Space m):
    (D ∘L D.adjoint).IsInvertible↔Function.Surjective D:=by
  refine ⟨fun h y=>⟨D.adjoint ((D ∘L D.adjoint).inverse y),h.self_apply_inverse y⟩,gram_invertible D⟩

lemma regularKer_dim (D:Space n→L[ℝ] Space m)(hs:Function.Surjective D)(hm:m+k=n):
    Module.finrank ℝ D.ker=k:=by
  have h:=D.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  simp at h
  omega

def kernelPlane (D:Space n→L[ℝ] Space m)(hs:Function.Surjective D)(hm:m+k=n):Plane n k:=
  ⟨D.ker,regularKer_dim D hs hm⟩

def kernelProjection (D:Space n→L[ℝ] Space m):Space n→L[ℝ] Space n:=
  ContinuousLinearMap.id ℝ (Space n)-D.adjoint ∘L (D ∘L D.adjoint).inverse ∘L D

lemma kernelProjection_eq (D:Space n→L[ℝ] Space m)(hs:Function.Surjective D)(hm:m+k=n):
    kernelProjection D=planeProjection (kernelPlane D hs hm):=by
  apply ContinuousLinearMap.ext
  intro v
  have hi:=gram_invertible D hs
  have hmem:kernelProjection D v∈D.ker:=by
    change D (v-D.adjoint ((D ∘L D.adjoint).inverse (D v)))=0
    rw [map_sub]
    exact sub_eq_zero.mpr (hi.self_apply_inverse (D v)).symm
  have horth:v-kernelProjection D v∈D.kerᗮ:=by
    have he:v-kernelProjection D v=D.adjoint ((D ∘L D.adjoint).inverse (D v)):=by
      change v-(v-D.adjoint ((D ∘L D.adjoint).inverse (D v)))=_
      abel
    rw [he,Submodule.mem_orthogonal']
    intro w hw
    rw [D.adjoint_inner_left]
    exact by simp [show D w=0 from hw]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hmem horth).symm

lemma kernelProjection_continuousAt (D:Space n→L[ℝ] Space m)(hs:Function.Surjective D):
    ContinuousAt kernelProjection D:=by
  have hG:Continuous (fun D:Space n→L[ℝ] Space m=>D ∘L D.adjoint):=
    continuous_id.clm_comp ContinuousLinearMap.adjoint.continuous
  obtain ⟨e,he⟩:=gram_invertible D hs
  have hi:ContinuousAt (ContinuousLinearMap.inverse:(Space m→L[ℝ] Space m)→Space m→L[ℝ] Space m)
      (D ∘L D.adjoint):=by
    rw [←ContinuousLinearMap.ringInverse_eq_inverse,←he]
    exact NormedRing.inverse_continuousAt e.toUnit
  have hGAt:ContinuousAt (fun S:Space n→L[ℝ] Space m=>S ∘L S.adjoint) D:=hG.continuousAt
  have hh:ContinuousAt (fun S:Space n→L[ℝ] Space m=>(S ∘L S.adjoint).inverse) D:=
    ContinuousAt.comp (f:=fun S:Space n→L[ℝ] Space m=>S ∘L S.adjoint)
      (g:=ContinuousLinearMap.inverse) hi hGAt
  exact continuousAt_const.sub (ContinuousLinearMap.adjoint.continuous.continuousAt.clm_comp
    (hh.clm_comp continuousAt_id))

lemma regularDomain_open (P:Space n→Space m)(hP:ContDiff ℝ 1 P):
    IsOpen {x|Function.Surjective (fderiv ℝ P x)}:=by
  let D:=fderiv ℝ P
  have hc:Continuous (fun x=>D x ∘L (D x).adjoint):=
    (hP.continuous_fderiv (by simp)).clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp (hP.continuous_fderiv (by simp)))
  have he:{x|Function.Surjective (fderiv ℝ P x)}=
      (fun x=>D x ∘L (D x).adjoint)⁻¹'{T|T.IsInvertible}:=by
    ext x
    exact (gram_invertible_iff (D x)).symm
  rw [he]
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hc

def regularDomain (P:Space n→Space m):Set (Space n):={x|Function.Surjective (fderiv ℝ P x)}

def tangentPlane (P:Space n→Space m)(hm:m+k=n)(x:Space n):Plane n k:=by
  classical
  exact if h:Function.Surjective (fderiv ℝ P x) then kernelPlane (fderiv ℝ P x) h hm
  else coordinatePlane (Fin.castLEEmb (by omega : k≤n))

lemma tangentPlane_eq (P:Space n→Space m)(hm:m+k=n){x:Space n}(hx:x∈regularDomain P):
    (tangentPlane P hm x).val=(fderiv ℝ P x).ker:=by
  change Function.Surjective (fderiv ℝ P x) at hx
  unfold tangentPlane
  rw [dif_pos hx]
  rfl

lemma tangentPlane_measurable (P:Space n→Space m)(hP:ContDiff ℝ 1 P)(hm:m+k=n):
    Measurable (tangentPlane P hm):=by
  classical
  have hD:MeasurableSet (regularDomain P):=(regularDomain_open P hP).measurableSet
  have hc:ContinuousOn (fun x=>kernelProjection (fderiv ℝ P x)) (regularDomain P):=by
    intro x hx
    exact ((kernelProjection_continuousAt _ hx).comp (hP.continuous_fderiv (by simp)).continuousAt).continuousWithinAt
  have hM:Measurable ((regularDomain P).piecewise
      (fun x=>kernelProjection (fderiv ℝ P x)) (fun _=>planeProjection (coordinatePlane (Fin.castLEEmb (show k≤n by omega))))) :=
    hc.measurable_piecewise (continuousOn_const) hD
  have he:planeProjection ∘ tangentPlane P hm=
    (regularDomain P).piecewise (fun x=>kernelProjection (fderiv ℝ P x))
      (fun _=>planeProjection (coordinatePlane (Fin.castLEEmb (show k≤n by omega)))):=by
    funext x
    by_cases hx:x∈regularDomain P
    · rw [Set.piecewise_eq_of_mem _ _ _ hx]
      change Function.Surjective (fderiv ℝ P x) at hx
      simp only [Function.comp_apply]
      unfold tangentPlane
      rw [dif_pos hx,kernelProjection_eq _ hx hm]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      change ¬Function.Surjective (fderiv ℝ P x) at hx
      simp only [Function.comp_apply]
      unfold tangentPlane
      rw [dif_neg hx]
  intro s hs
  obtain ⟨t,ht,rfl⟩:=hs
  change MeasurableSet ((planeProjection ∘ tangentPlane P hm)⁻¹' t)
  rw [he]
  exact hM ht

end
end R529
