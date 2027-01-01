module
public import R587.ActualSubgroupVNEmbedding
public import R587.ActualPhysicalToeplitzCLM
public import R587.ActualTracialNormContinuous
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra
variable {Γ Δ:Type*}[Group Γ][Group Δ][DecidableEq Γ][DecidableEq Δ]
variable (i:Γ→*Δ)(hi:Function.Injective i)
local instance : DecidableEq (SubgroupRightCoset i):=Classical.decEq _

theorem subgroupFiber_delta (x:Δ)(c:SubgroupRightCoset i):
    subgroupFiber i hi (deltaAt x) c=if c=subgroupCoset i x then deltaAt (subgroupCoordinate i x) else 0:=by
  rw [←subgroupFiberInject_delta i hi x,subgroupFiberInject_fiber]

include hi in
theorem subgroupCoordinate_mul (g:Γ)(x:Δ):
    subgroupCoordinate i (i g*x)=g*subgroupCoordinate i x:=
  congrArg Prod.snd (subgroupCosetEquiv_mul i hi g x)

theorem subgroupCoset_eq_identity_iff (x:Δ):subgroupCoset i x=subgroupCoset i 1 ↔ x∈i.range:=by
  constructor
  · intro h
    have H:=Quotient.exact h
    change x*(1:Δ)⁻¹∈i.range at H
    simpa using H
  · rintro ⟨g,rfl⟩
    simpa using subgroupCoset_mul i g 1

theorem actualSubgroupVN_coeff (A:GroupVNType Γ)(g:Γ):
    groupVNCoeffCLM (i g) (actualSubgroupVN i hi A)=groupVNCoeffCLM g A:=by
  rw [groupVNCoeffCLM_apply,groupVNCoeffCLM_apply]
  change (subgroupInduced i hi A.val (deltaAt 1)) (i g)=(A.val (deltaAt 1)) g
  let c:=subgroupCoset i (1:Δ)
  have hc:subgroupCoset i (i g)=c:=by simpa [c] using subgroupCoset_mul i g 1
  have hm:subgroupCoordinate i (i g)=g*subgroupCoordinate i 1:=by simpa using subgroupCoordinate_mul i hi g 1
  have H:=congrArg (fun v:GroupHilbert Γ=>v (subgroupCoordinate i (i g)))
    (subgroupInduced_fiber i hi A.val (deltaAt 1) c)
  rw [subgroupFiber_delta,if_pos rfl] at H
  change (subgroupInduced i hi A.val (deltaAt 1)) (i (subgroupCoordinate i (i g))*subgroupRep i c)=
    (A.val (deltaAt (subgroupCoordinate i 1))) (subgroupCoordinate i (i g)) at H
  rw [←hc,subgroupCoordinate_eq] at H
  rw [inv_mul_cancel_right] at H
  rw [H,groupVN_column A.val A.property,hm,mul_inv_cancel_right]
  rfl

theorem actualSubgroupVN_coeff_off (A:GroupVNType Γ){x:Δ}(hx:x∉i.range):
    groupVNCoeffCLM x (actualSubgroupVN i hi A)=0:=by
  rw [groupVNCoeffCLM_apply]
  change (subgroupInduced i hi A.val (deltaAt 1)) x=0
  have H:=congrArg (fun v:GroupHilbert Γ=>v (subgroupCoordinate i x))
    (subgroupInduced_fiber i hi A.val (deltaAt 1) (subgroupCoset i x))
  rw [subgroupFiber_delta,if_neg (fun h=>hx ((subgroupCoset_eq_identity_iff i x).mp h)),map_zero] at H
  change (subgroupInduced i hi A.val (deltaAt 1)) (i (subgroupCoordinate i x)*subgroupRep i (subgroupCoset i x))=0 at H
  rw [subgroupCoordinate_eq,inv_mul_cancel_right] at H
  exact H

theorem actualSubgroupVN_trace (A:GroupVNType Γ):
    groupVNComplexTrace.complexTrace (actualSubgroupVN i hi A)=groupVNComplexTrace.complexTrace A:=by
  change groupVectorTrace (subgroupInduced i hi A.val)=groupVectorTrace A.val
  rw [groupVectorTrace_eq_coeff,groupVectorTrace_eq_coeff]
  have H:=actualSubgroupVN_coeff i hi A 1
  rw [map_one,groupVNCoeffCLM_apply,groupVNCoeffCLM_apply] at H
  exact H

theorem actualSubgroupVN_Lp (A:GroupVNType Γ){p:ℝ}(hp:0<p):
    freeTracialNorm groupVNComplexTrace.realTrace (actualSubgroupVN i hi A) p=
      freeTracialNorm groupVNComplexTrace.realTrace A p:=by
  let e:=actualSubgroupVNStarHom i hi
  have hIso:Isometry e:=by
    intro x y
    rw [edist_dist,edist_dist,dist_eq_norm,dist_eq_norm,←map_sub]
    exact congrArg ENNReal.ofReal (actualSubgroupVN_norm i hi (x-y))
  have hE:Continuous e:=hIso.continuous
  have h:=e.map_cfc (fun t:ℝ=>t^(p/2)) (star A*A)
      (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn hE (IsSelfAdjoint.star_mul_self A)
      (by rw [map_mul,map_star];exact IsSelfAdjoint.star_mul_self _)
  rw [map_mul,map_star] at h
  unfold freeTracialNorm freeMoment
  rw [show cfc (fun t:ℝ=>t^(p/2)) (star (actualSubgroupVN i hi A)*actualSubgroupVN i hi A)=
      actualSubgroupVN i hi (cfc (fun t:ℝ=>t^(p/2)) (star A*A)) from h.symm]
  change (groupVNComplexTrace.realTrace (actualSubgroupVN i hi _))^(1/p)=_
  rw [←groupVNComplexTrace.re_eq,actualSubgroupVN_trace,groupVNComplexTrace.re_eq]

end R587
