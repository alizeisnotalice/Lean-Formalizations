module
public import R587.ActualCornerDegreeProducts
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set Complex
open scoped CStarAlgebra ComplexOrder ENNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

theorem paperCornerTrace_fourier_mass (D:SmallRadialProjection k)(X:CornerType (paperProjection n D)):
    HasSum (fun g:PaperGroup n k=>(k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2)
      ((paperCornerTrace n D).realTrace (star X*X)):=by
  let Y:PaperVN n k:=X
  have H:HasSum (fun g:PaperGroup n k=>‖groupVNCoeffCLM g Y‖^2) (‖(Y:GroupOp (PaperGroup n k)) deltaIdentity‖^2):=by
    simp_rw [groupVNCoeffCLM_apply]
    let x:GroupHilbert (PaperGroup n k):=(Y:GroupOp (PaperGroup n k)) deltaIdentity
    have hS:Summable (fun g:PaperGroup n k=>‖x g‖^2):=by
      simpa [Real.rpow_natCast] using (lp.memℓp x).summable (by norm_num:0<(2:ENNReal).toReal)
    have hE:(∑'g,‖x g‖^2)=‖x‖^2:=by
      simpa [Real.rpow_natCast] using (lp.norm_rpow_eq_tsum (by norm_num:0<(2:ENNReal).toReal) x).symm
    exact hE ▸ hS.hasSum
  have hT: (paperCornerTrace n D).realTrace (star X*X)=(k:ℝ)*‖(Y:GroupOp (PaperGroup n k)) deltaIdentity‖^2:=by
    rw [←(paperCornerTrace n D).re_eq]
    change (actualCornerComplexTraceCLM groupVNComplexTrace (paperProjection n D) (star X*X)).re=_
    rw [actualCornerComplexTraceCLM_apply,paperProjection_realTrace,inv_inv,Complex.smul_re,smul_eq_mul]
    change (k:ℝ)*(groupVectorTrace (star (Y:GroupOp (PaperGroup n k))*(Y:GroupOp (PaperGroup n k)))).re=_
    rw [groupVectorTrace_star_mul,Complex.ofReal_re]
  rw [hT]
  exact H.mul_left _

abbrev PaperSignGapIndex {n:ℕ}(S:Finset (List (Fin n×Bool))):Type:=
  Σw:{w:List (Fin n×Bool)//w∈S}, GapChoice n w.val false

def paperSignGapWord {S:Finset (List (Fin n×Bool))}(a:PaperSignGapIndex S):PaperGroup n k:=a.2.groupWord

theorem paperSignGapWord_injective (S:Finset (List (Fin n×Bool))):
    Function.Injective (paperSignGapWord (n:=n) (k:=k) (S:=S)):=by
  rintro ⟨u,C⟩ ⟨v,D⟩ h
  have he:u.val=v.val:=by
    by_contra hn
    have H:=gapChoiceSet_disjoint (k:=k) hn false false
    have hu:C.groupWord (k:=k)∈gapChoiceSet n k u.val false:=⟨C,rfl⟩
    have hv:C.groupWord (k:=k)∈gapChoiceSet n k v.val false:=⟨D,h.symm⟩
    exact Set.disjoint_left.mp H hu hv
  have H:u=v:=Subtype.ext he
  subst v
  have HH:C=D:=GapChoice.groupWord_injective (k:=k) h
  subst D
  rfl

theorem paperSignGapWord_range (S:Finset (List (Fin n×Bool))):
    Set.range (paperSignGapWord (n:=n) (k:=k) (S:=S))=⋃w∈S,gapChoiceSet n k w false:=by
  ext g
  constructor
  · rintro ⟨⟨w,C⟩,rfl⟩
    exact mem_iUnion.mpr ⟨w.val,mem_iUnion.mpr ⟨w.property,⟨C,rfl⟩⟩⟩
  · intro hg
    obtain ⟨w,hw⟩:=mem_iUnion.mp hg
    obtain ⟨hS,hw⟩:=mem_iUnion.mp hw
    obtain ⟨C,rfl⟩:=hw
    exact ⟨⟨⟨w,hS⟩,C⟩,rfl⟩

def paperDegreeSignMass (k:ℕ)(m:Fin n→ℕ)(w:List (Fin n×Bool)):ℝ:=
  (k:ℝ)*(paperPrefixScale k m n)^2*gapChoiceMassScale k w false

theorem paperDegreeSignMass_nonneg (D:SmallRadialProjection k)(m:Fin n→ℕ)(w:List (Fin n×Bool)):
    0≤paperDegreeSignMass k m w:=by
  unfold paperDegreeSignMass
  exact mul_nonneg (by positivity) (gapChoiceMassScale_pos D w false).le

theorem paperDegreeSignGap_mass (D:SmallRadialProjection k)(m:Fin n→ℕ)
    (a:PaperSignGapIndex (paperPrefixBlocks m n)):
    (k:ℝ)*‖groupVNCoeffCLM (paperSignGapWord (k:=k) a)
      ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)‖^2=
      paperDegreeSignMass k m a.1.val*a.2.weight D:=by
  rw [paperSignGapWord,paperDegreeProduct_coeff D m a.1.property, norm_smul,Real.norm_eq_abs]
  -- norm_smul introduces the real scale; its square is independent of sign.
  rw [mul_pow,sq_abs,gapChoiceFactor_sq_mass]
  unfold paperDegreeSignMass
  ring

theorem paperDegreeSignMass_sum (D:SmallRadialProjection k)(m:Fin n→ℕ):
    ∑w∈paperPrefixBlocks m n,paperDegreeSignMass k m w=1:=by
  let S:=paperPrefixBlocks m n
  let X:=freePrefixProduct (paperDegreePoly D m) n
  let f:=fun g:PaperGroup n k=>(k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2
  have hF:HasSum f 1:=by
    have H:=paperCornerTrace_fourier_mass D X
    rw [show (paperCornerTrace n D).realTrace (star X*X)=1 from paperDegreeProduct_norm_two D m] at H
    exact H
  let e:=paperSignGapWord (k:=k) (S:=S)
  have he:Function.Injective e:=paperSignGapWord_injective S
  have hSum:Summable (fun a:PaperSignGapIndex S=>f (e a)):=hF.summable.comp_injective he
  have hSupport:Function.support f⊆Set.range e:=by
    intro g hg
    rw [show Set.range e=⋃w∈S,gapChoiceSet n k w false from paperSignGapWord_range S]
    by_contra H
    have hZero:=paperDegreeProduct_support D m g H
    apply hg
    change (k:ℝ)*‖groupVNCoeffCLM g (X:PaperVN n k)‖^2=0
    rw [groupVNCoeffCLM_apply,hZero,norm_zero]
    simp
  have hMass:(∑'a:PaperSignGapIndex S,f (e a))=1:=by
    calc
      _=∑'a:Set.range e,f a.val:=((Equiv.ofInjective e he).tsum_eq (fun a:Set.range e=>f a.val))
      _=∑'g,f g:=tsum_subtype_eq_of_support_subset hSupport
      _=1:=hF.tsum_eq
  rw [hSum.tsum_sigma] at hMass
  have hRow:∀w:{w:List (Fin n×Bool)//w∈S},(∑'C:GapChoice n w.val false,f (e ⟨w,C⟩))=paperDegreeSignMass k m w.val:=by
    intro w
    have H:∀C:GapChoice n w.val false,f (e ⟨w,C⟩)=paperDegreeSignMass k m w.val*C.weight D:=
      fun C=>paperDegreeSignGap_mass D m ⟨w,C⟩
    simp_rw [H]
    rw [tsum_mul_left,(gapChoiceWeight_hasSum D w.val false).tsum_eq,mul_one]
  simp_rw [hRow] at hMass
  rw [tsum_fintype] at hMass
  simpa [S,Finset.sum_attach] using hMass

end PaperGenerator
end R587
