module
public import R529.RegularTangent
public import R529.ComponentPolynomials

@[expose] public section
namespace R529
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {n m k:ℕ}

def jacRows (U:Space n→Space k)(x:Space n):Fin k→Space n:=
  fun i=>(fderiv ℝ U x).adjoint (coordinateUnit i)

def tangentJacobian (P:Space n→Space m)(U:Space n→Space k)(hm:m+k=n)(x:Space n):ℝ:=
  projectedDet (tangentPlane P hm x) (jacRows U x)

lemma jacRows_continuous (U:Space n→Space k)(hU:ContDiff ℝ 1 U)(i:Fin k):
    Continuous (fun x=>jacRows U x i):=
  (ContinuousLinearMap.adjoint.continuous.comp (hU.continuous_fderiv (by simp))).clm_apply continuous_const

lemma jacRows_measurable (U:Space n→Space k)(hU:ContDiff ℝ 1 U):
    Measurable (jacRows U):=by
  apply measurable_pi_lambda
  intro i
  exact (jacRows_continuous U hU i).measurable

lemma tangentJacobian_measurable (P:Space n→Space m)(U:Space n→Space k)
    (hP:ContDiff ℝ 1 P)(hU:ContDiff ℝ 1 U)(hm:m+k=n):
    Measurable (tangentJacobian P U hm):=by
  have hM:Measurable (fun x:Space n=>((tangentPlane P hm x,jacRows U x):Plane n k×(Fin k→Space n))):=
    (tangentPlane_measurable P hP hm).prodMk (jacRows_measurable U hU)
  change Measurable ((fun p:Plane n k×(Fin k→Space n)=>projectedDet p.1 p.2) ∘
    (fun x:Space n=>(tangentPlane P hm x,jacRows U x)))
  exact (projectedDet_measurable (n:=n) (k:=k)).comp hM

lemma tangentJacobian_continuousOn (P:Space n→Space m)(U:Space n→Space k)
    (hP:ContDiff ℝ 1 P)(hU:ContDiff ℝ 1 U)(hm:m+k=n):
    ContinuousOn (tangentJacobian P U hm) (regularDomain P):=by
  let v:=fun x:Space n=>fun i:Fin k=>kernelProjection (fderiv ℝ P x) (jacRows U x i)
  have hv(i:Fin k):ContinuousOn (fun x=>v x i) (regularDomain P):=by
    intro x hx
    have hc:ContinuousAt (fun x=>kernelProjection (fderiv ℝ P x)) x:=
      (kernelProjection_continuousAt _ hx).comp (hP.continuous_fderiv (by simp)).continuousAt
    exact (hc.clm_apply (jacRows_continuous U hU i).continuousAt).continuousWithinAt
  have H:ContinuousOn (fun x=>Matrix.gram ℝ (v x)) (regularDomain P):=by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    exact (hv i).inner (hv j)
  have Hd:Continuous (fun A:Matrix (Fin k) (Fin k) ℝ=>A.det):=continuous_id.matrix_det
  refine (Real.continuous_sqrt.comp_continuousOn (Hd.comp_continuousOn H)).congr ?_
  intro x hx
  unfold tangentJacobian projectedDet projectedGram v
  have he:planeProjection (tangentPlane P hm x)=kernelProjection (fderiv ℝ P x):=by
    change Function.Surjective (fderiv ℝ P x) at hx
    rw [tangentPlane,dif_pos hx, kernelProjection_eq _ hx hm]
  simp [he]

def restrictedDerivative (U:Space n→Space k)(x:Space n)(E:Plane n k):E.val→L[ℝ] Space k:=
  fderiv ℝ U x ∘L E.val.subtypeL

lemma restrictedDerivative_normDet (U:Space n→Space k)(x:Space n)(E:Plane n k):
    (restrictedDerivative U x E).toLinearMap.normDet=projectedDet E (jacRows U x):=by
  rw [projectedDet_frame,(LinearMap.normDet_eq_norm_det_toMatrix _
    (planeBasis E) (EuclideanSpace.basisFun (Fin k) ℝ))]
  congr 2
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
  change fderiv ℝ U x (planeFrame E j) i=inner ℝ ((fderiv ℝ U x).adjoint (coordinateUnit i)) (planeFrame E j)
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [coordinateUnit,EuclideanSpace.inner_single_left]

lemma tangentJacobian_positive_iff (P:Space n→Space m)(U:Space n→Space k)
    (hm:m+k=n){x:Space n}(hx:x∈regularDomain P):
    0<tangentJacobian P U hm x↔((fderiv ℝ P x).prod (fderiv ℝ U x)).IsInvertible:=by
  let E:=tangentPlane P hm x
  let C:=restrictedDerivative U x E
  let A:Space n→L[ℝ] (Space m×Space k):=(fderiv ℝ P x).prod (fderiv ℝ U x)
  have he:E.val=(fderiv ℝ P x).ker:=tangentPlane_eq P hm hx
  have hr:Module.finrank ℝ (Space n)=Module.finrank ℝ (Space m×Space k):=by
    simp [Module.finrank_prod,hm]
  have hj:tangentJacobian P U hm x=C.toLinearMap.normDet:=(restrictedDerivative_normDet U x E).symm
  have hc:C.ker=⊥↔A.ker=⊥:=by
    rw [Submodule.eq_bot_iff,Submodule.eq_bot_iff]
    constructor
    · intro h v hv
      have hv1:fderiv ℝ P x v=0:=(Prod.mk_eq_zero.mp hv).1
      have hv2:fderiv ℝ U x v=0:=(Prod.mk_eq_zero.mp hv).2
      have vp:v∈E.val:=by rw [he];exact hv1
      have H:C ⟨v,vp⟩=0:=hv2
      exact congrArg Subtype.val (h _ H)
    · intro h v hv
      apply Subtype.ext
      have hvp:v.val∈(fderiv ℝ P x).ker:=he ▸ v.property
      apply h
      change (fderiv ℝ P x v.val,fderiv ℝ U x v.val)=0
      rw [show fderiv ℝ P x v.val=0 from hvp,show fderiv ℝ U x v.val=0 from hv]
      rfl
  have hi:A.IsInvertible↔A.ker=⊥:=by
    refine ⟨fun h=>LinearMap.ker_eq_bot.mpr h.injective,?_⟩
    intro h
    have hsur:A.range=⊤:=LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp (LinearMap.ker_eq_bot.mp h))
    exact ⟨ContinuousLinearEquiv.ofBijective A h hsur,ContinuousLinearEquiv.coe_ofBijective A h hsur⟩
  rw [←hi] at hc
  change 0<tangentJacobian P U hm x↔A.IsInvertible
  rw [hj]
  constructor
  · intro h
    apply hc.mp
    exact not_ne_iff.mp (fun hn=>h.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hn))
  · intro h
    apply lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    intro hn
    exact (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp hn.symm) (hc.mpr h)

end
end R529
