module
public import R587.OriginalScopeWordVocabulary
public import R587.ActualFreeFamilyWords
@[expose] public section
noncomputable section
namespace R587

-- Exact definition is in OriginalScopeWordVocabulary.

def CornerLetter.key : CornerLetter→ℕ
  | .gap=>0
  | .haar i _=>i+1

def cornerAllowed (a b:CornerLetter):Prop:=
  a.key≠b.key ∨ a=b ∧ a≠CornerLetter.gap

def cornerRunExpand : List (CornerLetter×ℕ)→List CornerLetter
  | []=>[]
  | (a,m)::w=>List.replicate (m+1) a++cornerRunExpand w

def cornerCompressRuns : List CornerLetter→List (CornerLetter×ℕ)
  | []=>[]
  | a::w=>match cornerCompressRuns w with
    | []=>[(a,0)]
    | (b,m)::v=>if a=b then (b,m+1)::v else (a,0)::(b,m)::v

theorem cornerCompressRuns_expand (w:List CornerLetter):
    cornerRunExpand (cornerCompressRuns w)=w:=by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    rw [cornerCompressRuns]
    split
    · rename_i he
      rw [he] at ih
      change ([]:List CornerLetter)=w at ih
      rw [←ih];rfl
    · rename_i b m v he
      rw [he] at ih
      change List.replicate (m+1) b++cornerRunExpand v=w at ih
      by_cases hab:a=b
      · subst b
        rw [if_pos rfl,cornerRunExpand,List.replicate_succ,List.cons_append,ih]
      · rw [if_neg hab]
        change a::(List.replicate (m+1) b++cornerRunExpand v)=a::w
        rw [ih]

theorem cornerCompressRuns_head (w:List CornerLetter):
    (cornerCompressRuns w).head?.map Prod.fst=w.head?:=by
  cases w with
  | nil=>rfl
  | cons a w=>
    rw [cornerCompressRuns]
    split
    · rfl
    · rename_i b m v he
      split
      · rename_i h;subst b;rfl
      · rfl

theorem cornerCompressRuns_keys (w:List CornerLetter)(hw:w.IsChain cornerAllowed):
    ((cornerCompressRuns w).map (fun p=>p.1.key)).IsChain (·≠·):=by
  induction w with
  | nil=>simp [cornerCompressRuns]
  | cons a w ih=>
    have hTail:=ih hw.tail
    have hHead:=cornerCompressRuns_head w
    rw [cornerCompressRuns]
    split
    · simp
    · rename_i b m v he
      rw [he] at hTail hHead
      simp only [List.head?_cons,Option.map_some] at hHead
      by_cases hab:a=b
      · subst b
        simpa only [ite_true,List.map_cons] using hTail
      · rw [if_neg hab,List.map_cons,List.map_cons]
        apply List.isChain_cons_cons.mpr
        refine ⟨?_,hTail⟩
        exact (hw.rel_head? (by rw [←hHead];simp)).resolve_right (fun H=>hab H.1)

theorem cornerCompressRuns_gap_length (w:List CornerLetter)(hw:w.IsChain cornerAllowed):
    ∀p∈cornerCompressRuns w,p.1=CornerLetter.gap→p.2=0:=by
  induction w with
  | nil=>simp [cornerCompressRuns]
  | cons a w ih=>
    have hTail:=ih hw.tail
    have hHead:=cornerCompressRuns_head w
    rw [cornerCompressRuns]
    split
    · simp
    · rename_i b m v he
      rw [he] at hTail hHead
      simp only [List.head?_cons,Option.map_some] at hHead
      by_cases hab:a=b
      · subst b
        rw [if_pos rfl]
        intro p hp hpg
        rcases List.mem_cons.mp hp with rfl|hp
        · have H:=hw.rel_head? (y:=a) (by rw [←hHead];simp)
          rcases H with H|H
          · exact False.elim (H rfl)
          · exact False.elim (H.2 hpg)
        · exact hTail p (by simp [hp]) hpg
      · rw [if_neg hab]
        intro p hp hpg
        rcases List.mem_cons.mp hp with rfl|hp
        · rfl
        · exact hTail p hp hpg

end R587
