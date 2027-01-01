module
public import R587.PublicPaperVocabulary
public import R587.ActualGroupTrace
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder InnerProductSpace

variable {Γ:Type*}[Group Γ][DecidableEq Γ]

-- R587.GroupVNType is defined in the literal public mathematical vocabulary.

-- R587.groupVNType_closed is defined in the literal public mathematical vocabulary.

def groupVNTraceCLM : GroupVNType Γ →L[ℂ] ℂ:=
  ((innerSL ℂ (deltaIdentity:GroupHilbert Γ)).comp (ContinuousLinearMap.apply ℂ _ (deltaIdentity:GroupHilbert Γ))).comp
    (groupVN Γ).toStarSubalgebra.toSubalgebra.toSubmodule.subtypeL

theorem groupVNTraceCLM_apply (A:GroupVNType Γ):groupVNTraceCLM A=groupVectorTrace (A:GroupOp Γ):=rfl

theorem groupVNTrace_nonneg (A:GroupVNType Γ)(hA:0≤A):0≤(groupVNTraceCLM A).re:=by
  have hA':0≤(A:GroupOp Γ):=hA
  have hp:=ContinuousLinearMap.nonneg_iff_isPositive.mp hA'
  simpa [groupVNTraceCLM_apply,groupVectorTrace] using hp.re_inner_nonneg_right (deltaIdentity:GroupHilbert Γ)

theorem groupVNTrace_star (A:GroupVNType Γ):groupVNTraceCLM (star A)=star (groupVNTraceCLM A):=by
  change groupVectorTrace (star (A:GroupOp Γ))=star (groupVectorTrace (A:GroupOp Γ))
  rw [groupVectorTrace_eq_coeff,groupVectorTrace_eq_coeff]
  simpa only [inv_one] using groupVN_adjoint_coeff (A:GroupOp Γ) A.property 1

theorem groupVNTraceCLM_faithful (A:GroupVNType Γ)(hA:0≤A)(hz:(groupVNTraceCLM A).re=0):A=0:=by
  let B:=cfc Real.sqrt A
  have hB:0≤B:=(cfc_nonneg_iff Real.sqrt A Real.continuous_sqrt.continuousOn hA.isSelfAdjoint).mpr
    (fun _ _=>Real.sqrt_nonneg _)
  have he:star B*B=A:=by
    rw [show star B=B from hB.isSelfAdjoint]
    unfold B
    rw [←cfc_mul Real.sqrt Real.sqrt A]
    calc
      _=cfc (fun x:ℝ=>x) A:=cfc_congr (fun x hx=>Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA hx))
      _=A:=cfc_id' ℝ A hA.isSelfAdjoint
  have H:groupVectorTrace (star (B:GroupOp Γ)*(B:GroupOp Γ))=0:=by
    have ht:groupVNTraceCLM (star B*B)=(‖(B:GroupOp Γ) deltaIdentity‖^2:ℝ):=groupVectorTrace_star_mul _
    rw [he] at ht
    have hr:=congrArg Complex.re ht
    rw [hz] at hr
    change 0=(((‖(B:GroupOp Γ) deltaIdentity‖^2:ℝ):ℂ)).re at hr
    rw [Complex.ofReal_re] at hr
    rw [groupVectorTrace_star_mul,←Complex.ofReal_zero]
    exact congrArg Complex.ofReal hr.symm
  have HB: (B:GroupOp Γ)=0:=groupVN_faithful _ B.property H
  have hb:B=0:=Subtype.ext HB
  rw [←he,hb,star_zero,mul_zero]

def groupVNRealTrace : RealTracialState (GroupVNType Γ) where
  toPositiveLinearMap:=
    { toLinearMap:=Complex.reCLM.toLinearMap.comp ((groupVNTraceCLM (Γ:=Γ)).restrictScalars ℝ).toLinearMap
      monotone':=by
        intro a b hab
        change (groupVNTraceCLM a).re≤(groupVNTraceCLM b).re
        have H:=groupVNTrace_nonneg (b-a) (sub_nonneg.mpr hab)
        simpa [map_sub] using H }
  normalized:=by change (groupVectorTrace (1:GroupOp Γ)).re=1;rw [groupVectorTrace_one];norm_num
  tracial:=by intro a b;exact congrArg Complex.re (groupVectorTrace_tracial _ _ a.property b.property)
  faithful:=fun a ha hz=>groupVNTraceCLM_faithful a ha hz

def groupVNComplexTrace : ComplexTracialState (GroupVNType Γ) where
  realTrace:=groupVNRealTrace
  complexTrace:=groupVNTraceCLM
  re_eq:=fun _=>rfl
  normalized:=groupVectorTrace_one
  star_eq:=groupVNTrace_star
  tracial:=fun a b=>groupVectorTrace_tracial _ _ a.property b.property

end R587
