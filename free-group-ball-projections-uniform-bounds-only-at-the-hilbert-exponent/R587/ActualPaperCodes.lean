module
public import R587.PublicPaperVocabulary
public import R587.ActualPrefixEmbedding
@[expose] public section
noncomputable section
namespace R587
open FreeGroup
set_option maxHeartbeats 2000000

-- R587.PaperGenerator is defined in the literal public mathematical vocabulary.

namespace PaperGenerator
def category {n k:ℕ}:PaperGenerator n k→ℕ
  | base0=>0
  | base1=>1
  | u _=>2
  | row _=>3
  | col _=>4

def bitWidth (n k:ℕ):ℕ:=Nat.clog 2 (n+2*k)

def bitFunction (n k:ℕ)(i:Fin (n+2*k)):Fin (bitWidth n k)→TargetLetter:=
  (Fintype.equivFinOfCardEq (α:=Fin (bitWidth n k)→TargetLetter)
    (n:=2^(bitWidth n k)) (by simp [Fintype.card_fun,TargetLetter])).symm
      ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_pow_clog (by norm_num) _)⟩

theorem bitFunction_injective (n k:ℕ):Function.Injective (bitFunction n k):=by
  intro i j h
  unfold bitFunction at h
  have H:= (Equiv.injective
    (Fintype.equivFinOfCardEq (α:=Fin (bitWidth n k)→TargetLetter)
    (n:=2^(bitWidth n k)) (by simp [Fintype.card_fun,TargetLetter])).symm) h
  exact Fin.ext (congrArg (fun x : Fin (2^(bitWidth n k))=>x.val) H)

def bitWord (n k:ℕ)(i:Fin (n+2*k)):List TargetLetter:=List.ofFn (bitFunction n k i)

theorem bitWord_injective (n k:ℕ):Function.Injective (bitWord n k):=by
  intro i j h
  apply bitFunction_injective n k
  funext t
  have H:=congrArg (fun w:List TargetLetter=>w[t.val]?) h
  simpa [bitWord,t.isLt] using H

def payload {n k:ℕ}:PaperGenerator n k→List TargetLetter
  | base0=>[]
  | base1=>[]
  | u i=>bitWord n k ⟨i.val,by omega⟩
  | row i=>bitWord n k ⟨i.val,by omega⟩
  | col j=>bitWord n k ⟨j.val,by omega⟩

def code {n k:ℕ}(a:PaperGenerator n k):List TargetLetter:=
  List.replicate a.category targetY++targetX::(a.payload++[targetY])

theorem payload_length {n k:ℕ}(a:PaperGenerator n k):
    a.payload.length=if a.category≤1 then 0 else bitWidth n k:=by
  cases a <;> simp [payload,category,bitWord]

theorem payload_category_injective {n k:ℕ}{a b:PaperGenerator n k}
    (hc:a.category=b.category)(hp:a.payload=b.payload):a=b:=by
  cases a <;> cases b <;> simp [category] at hc ⊢
  all_goals
    simp [payload] at hp
    have H:=bitWord_injective n k hp
    exact Fin.ext (congrArg (fun x : Fin (n+2*k)=>x.val) H)

theorem code_length {n k:ℕ}(a:PaperGenerator n k):
    a.code.length=a.category+2+(if a.category≤1 then 0 else bitWidth n k):=by
  simp [code,payload_length];omega

theorem code_ending {n k:ℕ}(a:PaperGenerator n k):a.code.getLast?=some targetY:=by
  unfold code
  rw [←List.cons_append,←List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
  rfl

theorem commonLength_prefix {α:Type*}[DecidableEq α](a t:List α):
    commonLength a (a++t)=a.length:=by
  induction a with
  | nil=>cases t <;> rfl
  | cons a as ih=>simp [commonLength,ih,Nat.add_comm]

/-- Different categories share precisely the initial y's of the shorter
category, not any label-specific bit. -/
theorem commonLength_category (v w:ℕ)(A B:List TargetLetter)(h:v≠w):
    commonLength (List.replicate v targetY++targetX::A) (List.replicate w targetY++targetX::B)=min v w:=by
  induction v generalizing w with
  | zero=>
    cases w with
    | zero=>contradiction
    | succ w=>simp [List.replicate_succ,commonLength,targetX,targetY]
  | succ v ih=>
    cases w with
    | zero=>simp [List.replicate_succ,commonLength,targetX,targetY]
    | succ w=>
      have hn:v≠w:=by omega
      simp only [List.replicate_succ,List.cons_append,commonLength,if_true,ih w hn]
      omega

theorem code_common_length_category {n k:ℕ}{a b:PaperGenerator n k}(h:a.category≠b.category):
    commonLength a.code b.code=min a.category b.category:=
  commonLength_category _ _ _ _ h

theorem paperCode_prefixFree {n k:ℕ}(a b:PaperGenerator n k)(h:a≠b):¬a.code<+:b.code:=by
  intro hp
  obtain ⟨t,ht⟩:=hp
  by_cases hc:a.category=b.category
  · have hlen:a.code.length=b.code.length:=by rw [code_length,code_length,hc]
    have ht0:t=[]:=by
      have H:=congrArg List.length ht
      rw [List.length_append,hlen] at H
      have hz:t.length=0:=by omega
      exact List.length_eq_zero_iff.mp hz
    subst t
    have he:a.code=b.code:=by simpa using ht
    have hp':a.payload=b.payload:=by
      unfold code at he
      rw [hc] at he
      exact List.append_cancel_right (List.cons.inj (List.append_cancel_left he)).2
    exact h (payload_category_injective hc hp')
  · have H:=commonLength_prefix a.code t
    rw [ht,code_common_length_category hc] at H
    have hlen:=code_length a
    omega

/-- Literal prefix-free family from the paper's categories 0,...,4,
with logarithmic payload length and fixed within-category lengths. -/
def prefixFamily (n k:ℕ):PrefixFamily (PaperGenerator n k) where
  code:=code
  ending:=code_ending
  prefixFree:=paperCode_prefixFree

theorem transitionCost_category {n k:ℕ}{a b:PaperGenerator n k}(h:a.category≠b.category):
    (transitionWord ((prefixFamily n k).code a) ((prefixFamily n k).code b)).length=
      (a.code.length-min a.category b.category)+(b.code.length-min a.category b.category):=by
  change (transitionWord a.code b.code).length=_
  rw [transitionWord_length,code_common_length_category h]

end PaperGenerator
end R587
