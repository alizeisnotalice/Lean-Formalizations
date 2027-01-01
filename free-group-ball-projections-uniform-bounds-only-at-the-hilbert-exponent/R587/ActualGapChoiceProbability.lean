module
public import R587.ActualPaperCornerGapCrosswalk
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set
variable {n k:ℕ}

theorem gapChoiceAllowed_hasSum (D:SmallRadialProjection k)(b:Bool):
    HasSum (fun g:{g:FreeRankTwo//paperGapAllowed b g}=>gapLawReal D b g.val) 1:=by
  have H:Summable (fun g:{g:FreeRankTwo//paperGapAllowed b g}=>gapLawReal D b g.val):=
    (gapLawReal_summable D b).comp_injective Subtype.val_injective
  have hS:Function.support (gapLawReal D b)⊆{g|paperGapAllowed b g}:=by
    intro x hx
    change paperGapAllowed b x
    intro h
    subst b
    intro he
    subst x
    apply hx
    change (k:ℝ)/(1-1/(k:ℝ))*‖(D.centered deltaIdentity) 1‖^2=0
    rw [gapCentered_coeff_identity]
    simp
  have hEq:(∑'g:{g:FreeRankTwo//paperGapAllowed b g},gapLawReal D b g.val)=1:=by
    exact (tsum_subtype_eq_of_support_subset hS).trans (gapLawReal_sum D b)
  rw [←hEq]
  exact H.hasSum

def gapChoiceLastEquiv (n:ℕ)(b:Bool):GapChoice n [] b≃{g:FreeRankTwo//paperGapAllowed b g} where
  toFun C:=⟨C.headGap,C.headAllowed⟩
  invFun g:=GapChoice.last g.val g.property
  left_inv C:=by cases C;rfl
  right_inv _:=rfl

def gapChoiceNextEquiv {a:Fin n×Bool}{w:List (Fin n×Bool)}{b:Bool}:
    GapChoice n (a::w) b≃{g:FreeRankTwo//paperGapAllowed b g}×GapChoice n w (nextGapFlag a w) where
  toFun C:=match C with | .next g h tail=>(⟨g,h⟩,tail)
  invFun x:=GapChoice.next x.1.val x.1.property x.2
  left_inv C:=by cases C;rfl
  right_inv _:=rfl

theorem gapChoiceWeight_nonneg (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    0≤C.weight D:=by
  induction C with
  | last g h=>exact gapLawReal_nonneg _ _ _
  | next g h C ih=>exact mul_nonneg (gapLawReal_nonneg _ _ _) ih

theorem gapChoiceWeight_hasSum (D:SmallRadialProjection k)(w:List (Fin n×Bool))(b:Bool):
    HasSum (fun C:GapChoice n w b=>C.weight D) 1:=by
  induction w generalizing b with
  | nil=>
    have h:=(gapChoiceLastEquiv n b).hasSum_iff.mpr (gapChoiceAllowed_hasSum D b)
    convert h using 1
    funext C;cases C;rfl
  | cons a w ih=>
    let E:=gapChoiceNextEquiv (a:=a) (w:=w) (b:=b)
    let f:=fun x:{g:FreeRankTwo//paperGapAllowed b g}×GapChoice n w (nextGapFlag a w)=>gapLawReal D b x.1.val*x.2.weight D
    have hRows:∀g:{g:FreeRankTwo//paperGapAllowed b g},HasSum (fun C:GapChoice n w (nextGapFlag a w)=>f (g,C)) (gapLawReal D b g.val):=by
      intro g
      have H:=(ih (nextGapFlag a w)).mul_left (gapLawReal D b g.val)
      simpa [f] using H
    have hSum:Summable f:=by
      apply (summable_prod_of_nonneg (fun x=>mul_nonneg (gapLawReal_nonneg D _ _) (gapChoiceWeight_nonneg D _))).mpr
      refine ⟨fun g=>(hRows g).summable,?_⟩
      have he:∀g:{g:FreeRankTwo//paperGapAllowed b g},(∑'C,f (g,C))=gapLawReal D b g.val:=fun g=>(hRows g).tsum_eq
      convert (gapChoiceAllowed_hasSum D b).summable using 1
      funext g
      exact he g
    have hTotal:(∑'x,f x)=1:=by
      rw [hSum.tsum_prod]
      have he:∀g:{g:FreeRankTwo//paperGapAllowed b g},(∑'C,f (g,C))=gapLawReal D b g.val:=fun g=>(hRows g).tsum_eq
      simp_rw [he]
      exact (gapChoiceAllowed_hasSum D b).tsum_eq
    have H:HasSum f 1:=hTotal ▸ hSum.hasSum
    apply E.hasSum_iff.mpr at H
    convert H using 1
    funext C
    cases C
    rfl

theorem GapChoice.groupWord_injective {w:List (Fin n×Bool)}{b:Bool}:
    Function.Injective (GapChoice.groupWord (n:=n) (k:=k) (w:=w) (b:=b)):=by
  intro C D h
  have H:=congrArg FreeGroup.toWord h
  rw [GapChoice.groupWord_toWord,GapChoice.groupWord_toWord] at H
  have hP:=GapPattern.word_injective_valid C.pattern_valid D.pattern_valid H
  clear h H
  induction C with
  | last g hg=>
    cases D with
    | last h hh=>
      change GapPattern.last (baseWord (n:=n) (k:=k) g)=GapPattern.last (baseWord h) at hP
      have he:=baseWord_injective (GapPattern.last.inj hP)
      subst h
      rfl
  | @next a w b g hg C ih=>
    cases D with
    | next h hh D=>
      change GapPattern.next (baseWord (n:=n) (k:=k) g) a.1 a.2 C.pattern=GapPattern.next (baseWord h) a.1 a.2 D.pattern at hP
      have he:=baseWord_injective (GapPattern.next.inj hP).1
      have hT:=ih (GapPattern.next.inj hP).2.2.2
      subst h;subst D
      rfl

theorem actual_gapChoice_probability (D:SmallRadialProjection k)(w:List (Fin n×Bool))(b:Bool):
    HasSum (fun C:GapChoice n w b=>‖groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w b)‖^2/
      gapChoiceMassScale k w b) 1:=by
  simp_rw [gapChoiceFactor_normalized_weight]
  exact gapChoiceWeight_hasSum D w b

end PaperGenerator
end R587
