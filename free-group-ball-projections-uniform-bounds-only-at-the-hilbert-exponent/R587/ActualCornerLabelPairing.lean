module
public import R587.ActualCornerLabelCoefficients
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set Complex
open scoped CStarAlgebra ComplexOrder
variable {n k:ℕ}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

abbrev paperLabelIndexType (n k:ℕ):Type:=paperMiddleGroup n k × (Fin k × Fin k)

def labelIntoTarget (e:PaperGroup n k→*FreeRankTwo)(x:paperLabelIndexType n k):FreeRankTwo:=
  e (labelledGroupWord x.2.1 x.2.2 x.1.val)

theorem labelIntoTarget_injective (e:PaperGroup n k→*FreeRankTwo)(he:Function.Injective e):
    Function.Injective (labelIntoTarget e):=by
  rintro ⟨g,i,j⟩ ⟨h,l,m⟩ hh
  have H:=he hh
  obtain ⟨hi,hj,hgh⟩:=labelledGroupWord_unique g.property h.property H
  change i=l at hi
  change j=m at hj
  subst l;subst m
  have H':g=h:=Subtype.ext hgh
  subst h
  rfl

theorem embeddedLabel_coeff (e:PaperGroup n k→*FreeRankTwo)(he:Function.Injective e)
    (D:SmallRadialProjection k)(X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0)(x:paperLabelIndexType n k):
    groupVNCoeffCLM (labelIntoTarget e x) (actualSubgroupVN e he (paperLabelledValue D X))=
      groupVNCoeffCLM x.1.val (X x.2.1 x.2.2:PaperVN n k):=by
  rw [labelIntoTarget,actualSubgroupVN_coeff,paperLabelledValue_coeff D X hX _ _ _ x.1.property]

theorem embeddedLabel_coeff_off (e:PaperGroup n k→*FreeRankTwo)(he:Function.Injective e)
    (D:SmallRadialProjection k)(X:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0){g:FreeRankTwo}(hg:g∉range (labelIntoTarget e)):
    groupVNCoeffCLM g (actualSubgroupVN e he (paperLabelledValue D X))=0:=by
  by_cases H:g∈e.range
  · obtain ⟨h,rfl⟩:=H
    rw [actualSubgroupVN_coeff]
    apply paperLabelledValue_coeff_off D X hX
    rintro ⟨i,j,u,hu,heq⟩
    apply hg
    refine ⟨⟨⟨u,hu⟩,i,j⟩,?_⟩
    exact congrArg e heq
  · exact actualSubgroupVN_coeff_off e he _ H

/-- Actual labelled and embedded group trace paired with the ball selector.
No amplification or artificial normalization appears on the left. The
right retains the original corner probability factor k times ambient mass. -/
theorem actual_labelled_Toeplitz_pair (D:SmallRadialProjection k)(hk:0<k)
    (e:PaperGroup n k→*FreeRankTwo)(he:Function.Injective e)(N:ℕ)
    (X Y:CStarMatrix (Fin k) (Fin k) (CornerType (paperProjection n D)))
    (hX:∀i j,(X i j:PaperVN n k)∈paperLabelAlgebra n k 0)
    (hY:∀i j,(Y i j:PaperVN n k)∈paperLabelAlgebra n k 0)
    (z:PaperGroup n k→ℂ)(r a:PaperGroup n k→ℤ)(I J:Set ℝ)
    (hz:∀g∉paperMiddleGroup n k,z g=0)
    (hCX:∀i j g,groupVNCoeffCLM g (X i j:PaperVN n k)=z g*toeplitzScalarCoeff I ((i:ℤ)-(j:ℤ)-r g))
    (hCY:∀i j g,groupVNCoeffCLM g (Y i j:PaperVN n k)=z g*toeplitzScalarCoeff J ((i:ℤ)-(j:ℤ)-r g))
    (hSel:∀i j g,z g≠0→(FreeGroup.norm (e (labelledGroupWord i j g))≤N↔r g+a g≤(i:ℤ)-(j:ℤ))):
    (groupVNComplexTrace.complexTrace (star (actualSubgroupVN e he (paperLabelledValue D Y))*
        ballVN 2 N (actualSubgroupVN e he (paperLabelledValue D X)))).im=
      toeplitzScalarWeightedPair k r a (fun g=>(k:ℝ)*‖z g‖^2) I J:=by
  classical
  let X':GroupVNType FreeRankTwo:=actualSubgroupVN e he (paperLabelledValue D X)
  let Y':GroupVNType FreeRankTwo:=actualSubgroupVN e he (paperLabelledValue D Y)
  let Z:=ballVN 2 N X'
  let f:FreeRankTwo→ℂ:=fun g=>star (groupVNCoeffCLM g Y')*groupVNCoeffCLM g Z
  have hF:Summable f:=by
    apply summable_of_ne_finset_zero (s:=freeWordBall 2 N)
    intro g hg
    unfold f Z
    rw [ballVN_coeff,ite_eq_right (fun h=>hg ((mem_freeWordBall 2 N g).mpr h)),mul_zero]
  let iota:=labelIntoTarget e
  have hInj:Function.Injective iota:=labelIntoTarget_injective e he
  have hS:Function.support f⊆range iota:=by
    intro g hg
    by_contra h
    apply hg
    unfold f Y'
    rw [embeddedLabel_coeff_off e he D Y hY h,star_zero,zero_mul]
  let F:=fun x:paperLabelIndexType n k=>f (iota x)
  have hSum:Summable F:=hF.comp_injective hInj
  have hReindex:(∑'g:FreeRankTwo,f g)=∑'x:paperLabelIndexType n k,F x:=by
    calc
      _=∑'g:range iota,f g.val:=(tsum_subtype_eq_of_support_subset hS).symm
      _=_:=((Equiv.ofInjective iota hInj).tsum_eq (fun g:range iota=>f g.val)).symm
  have hEntry:∀x:paperLabelIndexType n k,F x=
      if r x.1.val+a x.1.val≤(x.2.1:ℤ)-(x.2.2:ℤ) then
      (‖z x.1.val‖^2:ℝ)*(toeplitzScalarCoeff I ((x.2.1:ℤ)-(x.2.2:ℤ)-r x.1.val)*
        star (toeplitzScalarCoeff J ((x.2.1:ℤ)-(x.2.2:ℤ)-r x.1.val))) else 0:=by
    intro x
    unfold F f Z X' Y' iota
    rw [ballVN_coeff,embeddedLabel_coeff e he D Y hY,embeddedLabel_coeff e he D X hX,hCX,hCY]
    by_cases hs:z x.1.val=0
    · rw [hs]
      split_ifs <;> simp
    · simp only [labelIntoTarget,hSel _ _ _ hs]
      split_ifs
      · rw [star_mul]
        have hz':star (z x.1.val)*z x.1.val=((‖z x.1.val‖^2:ℝ):ℂ):=by
          rw [←Complex.normSq_eq_norm_sq]
          exact Complex.normSq_eq_conj_mul_self.symm
        rw [←hz']
        ring
      · simp
  change (groupVectorTrace (star (Y':GroupOp FreeRankTwo)*(Z:GroupOp FreeRankTwo))).im=_
  rw [groupVectorTrace_pair]
  change (∑'g:FreeRankTwo,f g).im=_
  rw [hReindex]
  change (∑'x:paperMiddleGroup n k × (Fin k×Fin k),F x).im=_
  rw [hSum.tsum_prod]
  have hRows:∀g:paperMiddleGroup n k,(∑'x:Fin k×Fin k,F (g,x))=
       (((k:ℝ)*‖z g.val‖^2:ℝ):ℂ)*toeplitzScalarEntryPair k (r g.val) (a g.val) I J:=by
    intro g
    simp_rw [hEntry]
    rw [tsum_fintype]
    have he: (∑ x:Fin k×Fin k,if r g.val+a g.val≤(x.1:ℤ)-(x.2:ℤ) then
          (‖z g.val‖^2:ℝ)*(toeplitzScalarCoeff I ((x.1:ℤ)-(x.2:ℤ)-r g.val)*
            star (toeplitzScalarCoeff J ((x.1:ℤ)-(x.2:ℤ)-r g.val))) else 0)=
        (‖z g.val‖^2:ℝ)*∑ x:Fin k×Fin k,if r g.val+a g.val≤(x.1:ℤ)-(x.2:ℤ) then
           toeplitzScalarCoeff I ((x.1:ℤ)-(x.2:ℤ)-r g.val)*star (toeplitzScalarCoeff J ((x.1:ℤ)-(x.2:ℤ)-r g.val)) else 0:=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> simp
    rw [he,toeplitzScalarEntryPair,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  simp_rw [hRows]
  have hs:Summable (fun g:paperMiddleGroup n k=>
      (((k:ℝ)*‖z g.val‖^2:ℝ):ℂ)*toeplitzScalarEntryPair k (r g.val) (a g.val) I J):=by
    convert hSum.prod using 1
    funext g
    exact (hRows g).symm
  rw [←Complex.imCLM_apply,Complex.imCLM.map_tsum hs]
  unfold toeplitzScalarWeightedPair
  have hSupport:Function.support (fun g:PaperGroup n k=>(k:ℝ)*‖z g‖^2*(toeplitzScalarEntryPair k (r g) (a g) I J).im)⊆
      (paperMiddleGroup n k:Set (PaperGroup n k)):=by
    intro g hg
    by_contra H
    apply hg
    simp [hz g H]
  rw [←tsum_subtype_eq_of_support_subset hSupport]
  apply tsum_congr
  intro g
  rw [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

end PaperGenerator
end R587
