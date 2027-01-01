module
public import R587.ActualGapChoiceWords
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup Set
open scoped Pointwise CStarAlgebra ComplexOrder
variable {n k:ℕ}

def gapChoiceSet (n k:ℕ)(w:List (Fin n×Bool))(b:Bool):Set (PaperGroup n k):=
  Set.range (GapChoice.groupWord (n:=n) (k:=k) (w:=w) (b:=b))

def gapChoiceFactor (D:SmallRadialProjection k):(w:List (Fin n×Bool))→(b:Bool)→PaperVN n k
  | [],b=>paperGapElement n D b
  | a::w,b=>paperGapElement n D b*(((groupLeftUnitary (paperTokenGroup (k:=k) a):unitary (PaperVN n k)):PaperVN n k)*gapChoiceFactor D w (nextGapFlag a w))

theorem gapChoiceFactor_support (D:SmallRadialProjection k)(w:List (Fin n×Bool))(b:Bool):
    groupColumnSupported (gapChoiceFactor D w b) (gapChoiceSet n k w b):=by
  induction w generalizing b with
  | nil=>
    apply groupColumnSupported_mono (paperGapElement_support (n:=n) D b)
    rintro x ⟨g,h,rfl⟩
    exact ⟨GapChoice.last g h,GapChoice.groupWord_last g h⟩
  | cons a w ih=>
    apply groupColumnSupported_mono (groupColumnSupported_mul (paperGapElement_support D b)
      (groupVNCoeff_unitary_left_support (paperTokenGroup a) _ _ (ih (nextGapFlag a w))))
    rintro x ⟨g,⟨h,hh,rfl⟩,t,⟨u,hu,y,⟨C,rfl⟩,rfl⟩,rfl⟩
    rw [Set.mem_singleton_iff] at hu
    subst u
    refine ⟨GapChoice.next h hh C,?_⟩
    rw [GapChoice.groupWord_next,mul_assoc]

theorem gapChoice_prefix_unique {w:List (Fin n×Bool)}{b:Bool}{a:Fin n×Bool}
    (g h:FreeRankTwo)(hg:paperGapAllowed b g)(hh:paperGapAllowed b h)
    (C D:GapChoice n w (nextGapFlag a w))
    (he:paperBaseMap n k g*(paperTokenGroup a*C.groupWord)=paperBaseMap n k h*(paperTokenGroup a*D.groupWord)):
    paperTokenGroup (k:=k) a*C.groupWord=paperTokenGroup a*D.groupWord:=by
  have H:(GapChoice.next g hg C).groupWord (k:=k)=(GapChoice.next h hh D).groupWord:=by
    simpa only [GapChoice.groupWord_next,mul_assoc] using he
  have hW:=congrArg FreeGroup.toWord H
  rw [GapChoice.groupWord_toWord,GapChoice.groupWord_toWord] at hW
  have hP:= GapPattern.word_injective_valid (GapChoice.next g hg C).pattern_valid (GapChoice.next h hh D).pattern_valid hW
  change GapPattern.next (baseWord g) a.1 a.2 C.pattern=GapPattern.next (baseWord h) a.1 a.2 D.pattern at hP
  have hp:= (GapPattern.next.inj hP)
  have hd:C.pattern.word=D.pattern.word:=congrArg GapPattern.word hp.2.2.2
  unfold GapChoice.groupWord
  rw [hd]

def GapChoice.coefficient (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):ℂ:=
  match C with
  | .last g _=>(if b then D.centered else D.Q) deltaIdentity g
  | .next g _ T=>((if b then D.centered else D.Q) deltaIdentity g)*T.coefficient D

/-- Actual unique countable Fourier product; inverse adjacent tokens require
a nonidentity gap, so the convolution has a unique admissible coefficient.
No abstract independence or surrogate distribution is assumed. -/
theorem gapChoiceFactor_coeff (D:SmallRadialProjection k){w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w b)=C.coefficient D:=by
  induction C with
  | @last b g h=>
    rw [GapChoice.groupWord_last]
    exact paperGapElement_coefficient D b g
  | @next a w b g hg C ih=>
    rw [GapChoice.groupWord_next,mul_assoc]
    change groupVNCoeffCLM (paperBaseMap n k g*(paperTokenGroup a*C.groupWord))
      (paperGapElement n D b*(((groupLeftUnitary (paperTokenGroup (k:=k) a):unitary (PaperVN n k)):PaperVN n k)*gapChoiceFactor D w (nextGapFlag a w)))=_
    rw [groupVNCoeff_mul_unique _ _ (paperGapSet n k b) ({paperTokenGroup a}*gapChoiceSet n k w (nextGapFlag a w))
      (paperGapElement_support D b)
      (groupVNCoeff_unitary_left_support _ _ _ (gapChoiceFactor_support D w (nextGapFlag a w))),
      paperGapElement_coefficient,groupVNCoeff_unitary_left,ih]
    · rfl
    · rintro x ⟨y,hy,z,⟨T,rfl⟩,rfl⟩ hx
      rw [Set.mem_singleton_iff] at hy
      subst y
      obtain ⟨h,hh,hE⟩:=hx
      have H:paperBaseMap n k g*(paperTokenGroup a*C.groupWord)=paperBaseMap n k h*(paperTokenGroup a*T.groupWord):=by
        rw [hE]
        simp only
        group
      exact (gapChoice_prefix_unique g h hg hh C T H).symm

end PaperGenerator
end R587
