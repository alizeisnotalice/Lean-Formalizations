module
public import R587.PublicPaperVocabulary
public import R587.ActualPaperCodes
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open FreeGroup
variable {n k:ℕ}

def paperExponents (L:ℕ):PaperGenerator n k→ℕ
  | base0=>1
  | base1=>1
  | u _=>L
  | row i=>L*(k-i.val)
  | col j=>L*(j.val+1)

theorem paperExponents_pos {L:ℕ}(h:0<L)(a:PaperGenerator n k):0<paperExponents L a:=by
  cases a <;> simp [paperExponents,h] <;> omega

def isMiddleWord (w:SignedWord (PaperGenerator n k)):Prop:=
  ∀ a∈w,a.1.category≤2

-- R587.PaperGenerator.markedWord is defined in the literal public mathematical vocabulary.

def uCount (w:SignedWord (PaperGenerator n k)):ℕ:=
  (w.filter fun a=>a.1.category=2).length

def baseCount (w:SignedWord (PaperGenerator n k)):ℕ:=
  (w.filter fun a=>a.1.category≤1).length

theorem central_middle_sum (L:ℕ)(w:SignedWord (PaperGenerator n k))
    (h:isMiddleWord w):(w.map fun a=>paperExponents L a.1).sum=
      L*uCount w+baseCount w:=by
  induction w with
  | nil=>rfl
  | cons a as ih =>
    have ha:a.1.category≤2:=h a (by simp)
    have ht:isMiddleWord as:=fun b hb=>h b (by simp [hb])
    rw [List.map_cons,List.sum_cons,ih ht]
    rcases a with ⟨g,b⟩
    cases g <;> simp [category,paperExponents,uCount,baseCount] at ha ⊢ <;> ring_nf

theorem central_marked_sum (L:ℕ)(i j:Fin k)(w:SignedWord (PaperGenerator n k))
    (h:isMiddleWord w):
    ((markedWord i j w).map fun a=>paperExponents L a.1).sum=
      L*(k+1-i.val+j.val+uCount w)+baseCount w:=by
  unfold markedWord
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_nil,List.sum_nil,add_zero,
    paperExponents]
  change L*(k-i.val)+((w.map fun a=>paperExponents L a.1).sum+L*(j.val+1))=L*(k+1-i.val+j.val+uCount w)+baseCount w
  rw [central_middle_sum L w h]
  have he:k+1-i.val=(k-i.val)+1:=by omega
  rw [he]
  ring

/-- The two distinct labels never cancel with the interior, including an
empty middle word. -/
theorem markedWord_clean (i j:Fin k)(w:SignedWord (PaperGenerator n k))
    (hw:cleanWord w)(hm:isMiddleWord w):cleanWord (markedWord i j w):=by
  have hh:cleanWord (w++[(col j,true)]):=by
    apply cleanWord_append hw (List.IsChain.singleton _)
    intro a ha b hb
    have hb':b=(col j,true):=by simpa using (Option.mem_some_iff.mp hb).symm
    subst b
    have hA:=hm a (List.mem_of_mem_getLast? ha)
    intro H
    have he:=congrArg (fun x:PaperGenerator n k×Bool=>x.1.category) H
    cases a with
    | mk a s =>simp [flipLetter,category] at he hA;omega
  unfold markedWord
  apply List.isChain_cons.mpr
  refine ⟨?_,hh⟩
  intro a ha H
  have hc:flipLetter (row (n:=n) i,true)=(row i,false):=rfl
  rw [hc] at H
  subst a
  have hm':(row i,false)∈w++[(col j,true)]:=List.mem_of_mem_head? ha
  rw [List.mem_append] at hm'
  rcases hm' with h|h
  · have H:=hm _ h
    simp [category] at H
  · simp at h

theorem edgeCost_eq_of_categories {a a' b b':PaperGenerator n k}
    (ha:a.category=a'.category)(hb:b.category=b'.category)(hne:a.category≠b.category):
    (transitionWord a.code b.code).length=(transitionWord a'.code b'.code).length:=by
  have hne':a'.category≠b'.category:=by rwa [←ha,←hb]
  rw [transitionWord_length,transitionWord_length,code_common_length_category hne,
    code_common_length_category hne',code_length a,code_length a',code_length b,code_length b',ha,hb]

theorem tailOverhead_col_independent (a:PaperGenerator n k×Bool)(ha:a.1.category≤3)
    (w:SignedWord (PaperGenerator n k))(hw:isMiddleWord w)(j j':Fin k):
    tailOverhead (prefixFamily n k) a (w++[(col j,true)])=
      tailOverhead (prefixFamily n k) a (w++[(col j',true)]):=by
  induction w generalizing a with
  | nil=>
    simp only [List.nil_append,tailOverhead]
    change (transitionWord a.1.code (col j:PaperGenerator n k).code).length+
      (col j:PaperGenerator n k).code.length=
      (transitionWord a.1.code (col j':PaperGenerator n k).code).length+
      (col j':PaperGenerator n k).code.length
    rw [edgeCost_eq_of_categories rfl (show (col j:PaperGenerator n k).category=(col j':PaperGenerator n k).category from rfl)
        (show a.1.category≠(col j:PaperGenerator n k).category by change a.1.category≠4;omega)]
    rw [code_length,code_length];rfl
  | cons b bs ih =>
    have hb:b.1.category≤3:=(hw b (by simp)).trans (by decide)
    have ht:isMiddleWord bs:=fun c hc=>hw c (by simp [hc])
    simp only [List.cons_append,tailOverhead]
    rw [ih b hb ht]

theorem marked_overhead_row_independent (w:SignedWord (PaperGenerator n k))(hw:isMiddleWord w)
    (i i' j:Fin k):
    codeOverhead (prefixFamily n k) (markedWord i j w)=
      codeOverhead (prefixFamily n k) (markedWord i' j w):=by
  unfold markedWord codeOverhead
  change (row i:PaperGenerator n k).code.length+
    tailOverhead (prefixFamily n k) (row i,true) (w++[(col j,true)])=
    (row i':PaperGenerator n k).code.length+
    tailOverhead (prefixFamily n k) (row i',true) (w++[(col j,true)])
  have hlen:(row i:PaperGenerator n k).code.length=(row i':PaperGenerator n k).code.length:=by
    rw [code_length,code_length];rfl
  rw [hlen]
  cases w with
  | nil=>
    simp only [List.nil_append,tailOverhead]
    apply congrArg ((row i':PaperGenerator n k).code.length+·)
    change (transitionWord (row i:PaperGenerator n k).code (col j:PaperGenerator n k).code).length+
      (col j:PaperGenerator n k).code.length=_
    rw [edgeCost_eq_of_categories (show (row i:PaperGenerator n k).category=(row i':PaperGenerator n k).category from rfl) rfl (by change 3≠4;decide)]
    rfl
  | cons a as =>
    simp only [List.cons_append,tailOverhead]
    apply congrArg ((row i':PaperGenerator n k).code.length+·)
    change (transitionWord (row i:PaperGenerator n k).code a.1.code).length+
      tailOverhead (prefixFamily n k) a (as++[(col j,true)])=_
    have hc:a.1.category≤2:=hw a (by simp)
    rw [edgeCost_eq_of_categories (show (row i:PaperGenerator n k).category=(row i':PaperGenerator n k).category from rfl) rfl (by change 3≠a.1.category;omega)]
    rfl

theorem marked_overhead_independent (w:SignedWord (PaperGenerator n k))(hw:isMiddleWord w)
    (i i' j j':Fin k):
    codeOverhead (prefixFamily n k) (markedWord i j w)=
      codeOverhead (prefixFamily n k) (markedWord i' j' w):=by
  rw [marked_overhead_row_independent w hw i i' j]
  change (row i':PaperGenerator n k).code.length+tailOverhead (prefixFamily n k) (row i',true) (w++[(col j,true)])=
    (row i':PaperGenerator n k).code.length+tailOverhead (prefixFamily n k) (row i',true) (w++[(col j',true)])
  rw [tailOverhead_col_independent (row i',true) (by change 3≤3;decide) w hw j j']

/-- The integer H comprises true E-central contributions and positive
prefix transition overhead, independent of row/column labels and L. -/
def markedH (hk:0<k)(w:SignedWord (PaperGenerator n k)):ℕ:=
  baseCount w+codeOverhead (prefixFamily n k) (markedWord ⟨0,hk⟩ ⟨0,hk⟩ w)

theorem marked_length_literal (L:ℕ)(hL:0<L)(hk:0<k)
    (w:SignedWord (PaperGenerator n k))(hw:cleanWord w)(hm:isMiddleWord w)(i j:Fin k):
    FreeGroup.norm (prefixLift (prefixFamily n k) (paperExponents L) (FreeGroup.mk (markedWord i j w)))=
      L*(k+1-i.val+j.val+uCount w)+markedH hk w:=by
  rw [prefixLift_norm _ _ (paperExponents_pos hL),FreeGroup.toWord_mk,
    cleanWord_reduce _ (markedWord_clean i j w hw hm),central_marked_sum L i j w hm,
    marked_overhead_independent w hm i ⟨0,hk⟩ j ⟨0,hk⟩]
  unfold markedH
  omega

/-- The literal map in the manuscript is faithful for all positive L. -/
theorem marked_prefix_embedding_injective (L:ℕ)(hL:0<L):
    Function.Injective (prefixLift (prefixFamily n k) (paperExponents L)):=
  prefixLift_injective _ _ (paperExponents_pos hL)

end PaperGenerator
end R587
