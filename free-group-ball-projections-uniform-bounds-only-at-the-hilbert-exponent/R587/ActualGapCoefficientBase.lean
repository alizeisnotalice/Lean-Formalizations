module
public import R587.ActualPaperGroupFactors
public import R587.ActualGapPatternInjective
public import R587.ActualGroupUniqueConvolution
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open scoped CStarAlgebra ComplexOrder Pointwise
open Set FreeGroup
variable {n k:ℕ}

def paperGapElement (n:ℕ)(D:SmallRadialProjection k)(b:Bool):PaperVN n k:=
  if b then paperBaseEmbed n k ⟨D.centered,D.centered_mem⟩ else (paperProjection n D).val

def paperGapAllowed (b:Bool)(g:FreeRankTwo):Prop:= b = true → g ≠ 1

def paperGapSet (n k:ℕ)(b:Bool):Set (PaperGroup n k):=
  {x|∃g:FreeRankTwo,paperGapAllowed b g ∧ paperBaseMap n k g=x}

theorem paperGapSet_mem_iff (b:Bool)(g:FreeRankTwo):
    paperBaseMap n k g∈paperGapSet n k b ↔ paperGapAllowed b g:=by
  constructor
  · rintro ⟨x,hx,he⟩
    exact paperBaseMap_injective he ▸ hx
  · intro h;exact ⟨g,h,rfl⟩

theorem paperGapElement_coefficient (D:SmallRadialProjection k)(b:Bool)(g:FreeRankTwo):
    groupVNCoeffCLM (paperBaseMap n k g) (paperGapElement n D b)=
    (if b then D.centered else D.Q) deltaIdentity g:=by
  cases b
  · exact actualSubgroupVN_coeff (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩ g
  · exact actualSubgroupVN_coeff (paperBaseMap n k) paperBaseMap_injective ⟨D.centered,D.centered_mem⟩ g

theorem paperGapElement_support (D:SmallRadialProjection k)(b:Bool):
    groupColumnSupported (paperGapElement n D b) (paperGapSet n k b):=by
  intro x hx
  change groupVNCoeffCLM x (paperGapElement n D b)=0
  by_cases h:x∈(paperBaseMap n k).range
  · obtain ⟨g,rfl⟩:=h
    rw [paperGapElement_coefficient]
    have H:¬paperGapAllowed b g:=fun hg=>hx ((paperGapSet_mem_iff b g).mpr hg)
    cases b
    · exact False.elim (H (by intro h;contradiction))
    · have hg:g=1:=by by_contra h;exact H (fun _=>h)
      subst g
      exact gapCentered_coeff_identity D
  · cases b
    · exact actualSubgroupVN_coeff_off (paperBaseMap n k) paperBaseMap_injective ⟨D.Q,D.mem⟩ h
    · exact actualSubgroupVN_coeff_off (paperBaseMap n k) paperBaseMap_injective ⟨D.centered,D.centered_mem⟩ h

def paperTokenGroup (a:Fin n×Bool):PaperGroup n k:=FreeGroup.mk [(u a.1,a.2)]

theorem paperTokenGroup_word (a:Fin n×Bool):(paperTokenGroup (k:=k) a).toWord=[(u a.1,a.2)]:=by
  rw [paperTokenGroup,FreeGroup.toWord_mk,cleanWord_reduce _ (List.isChain_singleton _)]

theorem paperTokenGroup_injective:Function.Injective (paperTokenGroup (n:=n) (k:=k)):=by
  intro a b h
  have H:=congrArg FreeGroup.toWord h
  rw [paperTokenGroup_word,paperTokenGroup_word] at H
  have H':(u a.1,a.2)=(u b.1,b.2):=List.cons.inj H |>.1
  exact Prod.ext (PaperGenerator.u.inj (congrArg Prod.fst H')) (congrArg (fun v:PaperGenerator n k×Bool=>v.2) H')

theorem paperGap_mul_token_word (g:FreeRankTwo)(a:Fin n×Bool):
    (paperBaseMap n k g*paperTokenGroup a).toWord=baseWord g++[(u a.1,a.2)]:=by
  rw [←show FreeGroup.mk (baseWord (n:=n) (k:=k) g)=paperBaseMap n k g from by rw [←paperBaseMap_word,FreeGroup.mk_toWord],
    paperTokenGroup,FreeGroup.mul_mk,FreeGroup.toWord_mk]
  apply cleanWord_reduce
  apply cleanWord_append (baseWord_clean _) (List.isChain_singleton _)
  intro x hx y hy he
  have H:=baseWord_last_category g x hx
  have H':y=(u a.1,a.2):=(Option.mem_some_iff.mp hy).symm
  rw [H'] at he
  have H'':(flipLetter x).1.category=2:=by rw [←he];rfl
  change x.1.category=2 at H''
  omega

end PaperGenerator
end R587
