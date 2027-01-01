module
public import R587.ActualGapCoefficientBase
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}

def nextGapFlag (a:Fin n×Bool)(w:List (Fin n×Bool)):Bool:=
  match w with | []=>false | b::_=>decide (b=flipLetter a)

/-- Exactly one gap between tokens, and no identity gap at inverse adjacency.
The head flag records the same rule inherited from the previous token. -/
inductive GapChoice (n:ℕ):List (Fin n×Bool)→Bool→Type
  | last {b:Bool}(g:FreeRankTwo)(h:paperGapAllowed b g):GapChoice n [] b
  | next {a:Fin n×Bool}{w:List (Fin n×Bool)}{b:Bool}
      (g:FreeRankTwo)(h:paperGapAllowed b g)(tail:GapChoice n w (nextGapFlag a w)):GapChoice n (a::w) b

def GapChoice.headGap {w:List (Fin n×Bool)}{b:Bool}:GapChoice n w b→FreeRankTwo
  | .last g _=>g
  | .next g _ _=>g

theorem GapChoice.headAllowed {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    paperGapAllowed b C.headGap:=by cases C <;> assumption

def GapChoice.pattern {w:List (Fin n×Bool)}{b:Bool}:GapChoice n w b→GapPattern n k
  | .last g _=>.last (baseWord g)
  | @GapChoice.next _ a _ _ g _ C=>.next (baseWord g) a.1 a.2 C.pattern

theorem GapChoice.pattern_valid {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    (C.pattern (k:=k)).validGaps:=by
  induction C with
  | last g h=>
    intro a ha
    have he:a=baseWord g:=by simpa [pattern,GapPattern.gaps] using ha
    rw [he]
    exact ⟨baseWord_base _,baseWord_clean _⟩
  | @next a w b g h C ih=>
    intro x hx
    simp only [pattern,GapPattern.gaps,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact ⟨baseWord_base _,baseWord_clean _⟩
    · exact ih _ hx

theorem GapChoice.pattern_head {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b)
    (z:PaperGenerator n k×Bool)(hz:z∈(C.pattern (k:=k)).word.head?):
    z.1.category≤1 ∨ ∃a∈w.head?,C.headGap=1∧z=(u a.1,a.2):=by
  cases C with
  | last g h=>
    exact Or.inl (baseWord_head_category g z (by simpa [pattern,GapPattern.word,GapPattern.blocks] using hz))
  | @next a w b g h C=>
    have he:(GapChoice.next (a:=a) g h C).pattern.word=baseWord (n:=n) (k:=k) g++(u a.1,a.2)::C.pattern.word:=by
      simp [pattern,GapPattern.word,GapPattern.blocks]
    rw [he] at hz
    by_cases hg:g=1
    · have hn:baseWord (n:=n) (k:=k) g=[]:=(patternOfGaps_baseWord_nil _).mpr hg
      rw [hn,List.nil_append] at hz
      exact Or.inr ⟨a,by simp,hg,(Option.mem_some_iff.mp hz).symm⟩
    · have hn:baseWord (n:=n) (k:=k) g≠[]:=fun h=>(hg ((patternOfGaps_baseWord_nil _).mp h))
      rw [List.head?_append_of_ne_nil _ hn] at hz
      exact Or.inl (baseWord_head_category g z hz)

theorem GapChoice.pattern_clean {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    cleanWord (C.pattern (k:=k)).word:=by
  induction C with
  | last g h=>simpa [pattern,GapPattern.word,GapPattern.blocks] using baseWord_clean (n:=n) (k:=k) g
  | @next a w b g h C ih=>
    change cleanWord (baseWord (n:=n) (k:=k) g++(u a.1,a.2)::C.pattern.word)
    apply cleanWord_append (baseWord_clean _) (cleanWord_append (List.isChain_singleton _) ih ?_) ?_
    · intro x hx y hy H
      have hx':x=(u a.1,a.2):=(Option.mem_some_iff.mp hx).symm
      rw [hx'] at H
      obtain hc|⟨j,hj,hg,hy'⟩:=C.pattern_head y hy
      · have H':y.1.category=2:=by rw [H];rfl
        omega
      · have hInv:j=flipLetter a:=by
          rw [hy'] at H
          apply Prod.ext
          · exact PaperGenerator.u.inj (congrArg Prod.fst H)
          · exact congrArg (fun v:PaperGenerator n k×Bool=>v.2) H
        cases w with
        | nil=>simp at hj
        | cons z w=>
          have hz:z=j:=Option.mem_some_iff.mp hj
          have hFlag:nextGapFlag a (z::w)=true:=by
            simp [nextGapFlag,hz,hInv]
          exact C.headAllowed hFlag hg
    · intro x hx y hy H
      have hc:=baseWord_last_category g x hx
      have hy':y=(u a.1,a.2):=(Option.mem_some_iff.mp hy).symm
      rw [hy'] at H
      have H':x.1.category=2:=by
        have h:=congrArg (fun v:PaperGenerator n k×Bool=>v.1.category) H
        exact h.symm
      omega

def GapChoice.groupWord {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):PaperGroup n k:=
  FreeGroup.mk C.pattern.word

theorem GapChoice.groupWord_toWord {w:List (Fin n×Bool)}{b:Bool}(C:GapChoice n w b):
    (C.groupWord (k:=k)).toWord=C.pattern.word:=by
  rw [groupWord,FreeGroup.toWord_mk,cleanWord_reduce _ C.pattern_clean]

theorem GapChoice.groupWord_last {b:Bool}(g:FreeRankTwo)(h:paperGapAllowed b g):
    ((GapChoice.last (n:=n) g h).groupWord (k:=k))=paperBaseMap n k g:=by
  unfold groupWord
  simp only [pattern,GapPattern.word,GapPattern.blocks,List.flatten_cons,List.flatten_nil,List.append_nil]
  rw [←paperBaseMap_word,FreeGroup.mk_toWord]

theorem GapChoice.groupWord_next {a:Fin n×Bool}{w:List (Fin n×Bool)}{b:Bool}(g:FreeRankTwo)(h:paperGapAllowed b g)
    (C:GapChoice n w (nextGapFlag a w)):
    ((GapChoice.next g h C).groupWord (k:=k))=paperBaseMap n k g*paperTokenGroup a*C.groupWord:=by
  unfold groupWord
  change FreeGroup.mk (baseWord g++(u a.1,a.2)::C.pattern.word)=_
  rw [show (u a.1,a.2)::C.pattern.word=[(u a.1,a.2)]++C.pattern.word from rfl,←List.append_assoc,←FreeGroup.mul_mk,←FreeGroup.mul_mk,←paperBaseMap_word,FreeGroup.mk_toWord]
  rfl

end PaperGenerator
end R587
