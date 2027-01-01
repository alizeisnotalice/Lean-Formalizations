module
public import R587.OriginalScopeChoiceVocabulary
public import R587.ActualWordReduction
public import R587.ActualCoprodFreeSubgroups
@[expose] public section
noncomputable section
namespace R587
namespace ArbitraryGap
open Monoid.CoprodI
universe u
variable {E J : Type u} [Group E] [DecidableEq E] [DecidableEq J]
-- Actual choice definitions are the shared vocabulary.
theorem Choice.headAllowed {w:List (J×Bool)}{b:Bool}(C:Choice E J w b):allowed b C.headGap := by cases C <;> assumption

-- Shared group-word function.

def leftBasePair (g:E) (t:W E J) (ht:t.fstIdx≠some false) : Word.Pair (factors E J) false :=
  ⟨g,t,ht⟩

def leftTokenPair (a:J×Bool) (t:W E J) : Word.Pair (factors E J) true :=
  let P := Word.equivPair true t
  ⟨FreeGroup.mk [a]*P.head,P.tail,P.fstIdx_ne⟩

theorem leftTokenPair_prod (a:J×Bool) (t:W E J) :
    (Word.rcons (leftTokenPair a t)).prod = token a * t.prod := by
  rw [Word.prod_rcons]
  unfold leftTokenPair token letters
  rw [map_mul,mul_assoc]
  congr 1
  rw [←Word.prod_rcons]
  congr 1
  exact (Word.equivPair true).symm_apply_apply t

theorem leftTokenPair_head (a:J×Bool)(t:W E J) :
    Word.equivPair true (Word.rcons (leftTokenPair a t))=leftTokenPair a t :=
  (Word.equivPair true).apply_symm_apply _

theorem leftBasePair_head (g:E)(t:W E J)(ht:t.fstIdx≠some false) :
    Word.equivPair false (Word.rcons (leftBasePair g t ht))=leftBasePair g t ht :=
  (Word.equivPair false).apply_symm_apply _

theorem free_cons_toWord (a:J×Bool)(v:FreeGroup J)
    (h:∀z∈v.toWord.head?,z≠flipLetter a) :
    (FreeGroup.mk [a]*v).toWord=a::v.toWord:=by
  rw [←(FreeGroup.mk_toWord (x:=v)),FreeGroup.mul_mk,FreeGroup.toWord_mk]
  rw [FreeGroup.toWord_mk,FreeGroup.reduce_toWord]
  change FreeGroup.reduce (a::v.toWord)=a::v.toWord
  apply cleanWord_reduce
  exact (toWord_cleanWord v).cons h

/-- Genuine reduced free-product decomposition: leading E gap and first
individual free-generator letter are recoverable from the group word. -/
theorem Choice.normalLeading {w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    ∃ T:W E J,T.fstIdx≠some false ∧
      C.groupWord=base C.headGap*T.prod ∧
      ((Word.equivPair true T).head:FreeGroup J).toWord.head?=w.head? :=by
  induction C with
  | last g h=>
    refine ⟨Word.empty,by simp [Word.fstIdx,Word.empty],?_,?_⟩
    · simp [Choice.groupWord,Choice.headGap]
    · rw [Word.equivPair_eq_of_fstIdx_ne (by simp [Word.fstIdx,Word.empty])]
      simp
  | @next a w b g h C ih=>
    obtain ⟨T,hT,hprod,hHead⟩:=ih
    let U:=Word.rcons (leftBasePair C.headGap T hT)
    have hUprod:U.prod=C.groupWord:=by
      rw [Word.prod_rcons]
      exact hprod.symm
    have hNoCancel:∀z∈((Word.equivPair true U).head:FreeGroup J).toWord.head?,z≠flipLetter a:=by
      by_cases hg:C.headGap=1
      · have hu:U=T:=by simp [U,leftBasePair,Word.rcons,hg]
        rw [hu,hHead]
        intro z hz he
        cases w with
        | nil=>simp at hz
        | cons j l=>
          have hz':j=z:=Option.mem_some_iff.mp hz
          have hf:nextFlag a (j::l)=true:=by simp [nextFlag,hz',he]
          exact C.headAllowed hf hg
      · have hUidx:U.fstIdx=some false:=by simp [U,leftBasePair,Word.rcons,hg]
        rw [Word.equivPair_eq_of_fstIdx_ne (by simp [hUidx])]
        simp
    let P:=leftTokenPair a U
    have hPword:(P.head:FreeGroup J).toWord =
        a::((Word.equivPair true U).head:FreeGroup J).toWord:=
      free_cons_toWord a _ hNoCancel
    have hPne:P.head≠1:=by
      intro hp
      rw [hp] at hPword
      simp at hPword
    let T':=Word.rcons P
    have hTidx:T'.fstIdx=some true:=by simp [T',Word.rcons,hPne]
    refine ⟨T',by simp [hTidx],?_,?_⟩
    · change base g*token a*C.groupWord=base g*T'.prod
      rw [show T'.prod=token a*U.prod from leftTokenPair_prod a U,hUprod,mul_assoc]
    · change ((Word.equivPair true (Word.rcons (leftTokenPair a U))).head:FreeGroup J).toWord.head?=some a
      rw [leftTokenPair_head]
      change (P.head:FreeGroup J).toWord.head?=some a
      rw [hPword]
      rfl

theorem Choice.recoverLeading {w:List (J×Bool)}{b:Bool}(C:Choice E J w b):
    let P:=Word.equivPair false (Word.equiv C.groupWord)
    (P.head:E)=C.headGap ∧
      ((Word.equivPair true P.tail).head:FreeGroup J).toWord.head?=w.head? :=by
  obtain ⟨T,hT,hProd,hHead⟩:=C.normalLeading
  have he:Word.equiv C.groupWord=Word.rcons (leftBasePair C.headGap T hT):=by
    apply Word.equiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change C.groupWord=(Word.rcons (leftBasePair C.headGap T hT)).prod
    rw [Word.prod_rcons]
    exact hProd
  dsimp only
  rw [he,leftBasePair_head]
  exact ⟨rfl,hHead⟩

-- Shared gap list.

theorem Choice.equalLeading {w v:List (J×Bool)}{b b':Bool}
    (C:Choice E J w b)(D:Choice E J v b')(h:C.groupWord=D.groupWord):
    C.headGap=D.headGap ∧ w.head?=v.head?:=by
  have hC:=C.recoverLeading
  have hD:=D.recoverLeading
  dsimp only at hC hD
  rw [h] at hC
  exact ⟨hC.1.symm.trans hD.1,hC.2.symm.trans hD.2⟩

end ArbitraryGap
end R587
