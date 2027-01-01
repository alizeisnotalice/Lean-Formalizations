module
public import R587.ActualPrefixTransition
@[expose] public section
noncomputable section
namespace R587
open FreeGroup
set_option maxHeartbeats 2000000
variable {G:Type*}[DecidableEq G]

/-- Actual positive, ending-y, pairwise prefix-free code words. Exponents
are separately supplied, so code overhead is independent of them. -/
structure PrefixFamily (G:Type*) where
  code:G→List TargetLetter
  ending:∀g,(code g).getLast?=some targetY
  prefixFree:∀a b,a≠b→¬code a<+:code b

def centralWord (e:G→ℕ)(a:G×Bool):SignedWord TargetLetter:=
  List.replicate (e a.1) (targetX,a.2)

theorem centralWord_clean (e:G→ℕ)(a:G×Bool):cleanWord (centralWord e a):=by
  apply List.isChain_replicate_of_rel
  rcases a with ⟨a,s⟩;cases s <;> simp [flipLetter]

theorem centralWord_nonempty (e:G→ℕ)(he:∀g,0<e g)(a:G×Bool):
    centralWord e a≠[]:=by
  intro h
  have H:=congrArg List.length h
  simp [centralWord] at H
  exact (Nat.ne_of_gt (he a.1)) H

theorem centralWord_head (e:G→ℕ)(he:∀g,0<e g)(a:G×Bool):
    (centralWord e a).head?=some (targetX,a.2):=by
  unfold centralWord
  obtain ⟨n,hn⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (he a.1))
  rw [hn,List.replicate_succ];rfl

theorem centralWord_last (e:G→ℕ)(he:∀g,0<e g)(a:G×Bool):
    (centralWord e a).getLast?=some (targetX,a.2):=by
  unfold centralWord
  rw [←List.head?_reverse,List.reverse_replicate]
  exact centralWord_head e he a

theorem centralWord_mk (e:G→ℕ)(a:G×Bool):
    FreeGroup.mk (centralWord e a)=
      (FreeGroup.mk [(targetX,a.2)])^(e a.1):=by
  unfold centralWord
  generalize e a.1=n
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ,show (targetX,a.2)::List.replicate n (targetX,a.2)=
      [(targetX,a.2)]++List.replicate n (targetX,a.2) from rfl,←FreeGroup.mul_mk,ih,pow_succ']

theorem centralWord_flip_mk (e:G→ℕ)(a:G):
    FreeGroup.mk (centralWord e (a,false))=(FreeGroup.mk (centralWord e (a,true)))⁻¹:=by
  rw [centralWord_mk,centralWord_mk,FreeGroup.mk_eq_inv_of,FreeGroup.mk_eq_of,inv_pow]

def prefixGenerator (C:PrefixFamily G)(e:G→ℕ)(a:G):FreeGroup TargetLetter:=
  FreeGroup.mk (positiveWord (C.code a))*FreeGroup.mk (centralWord e (a,true))*
    (FreeGroup.mk (positiveWord (C.code a)))⁻¹

def prefixLift (C:PrefixFamily G)(e:G→ℕ):FreeGroup G→*FreeGroup TargetLetter:=
  FreeGroup.lift (prefixGenerator C e)

theorem prefixGenerator_actual (C:PrefixFamily G)(e:G→ℕ)(a:G):
    prefixGenerator C e a=
      FreeGroup.mk (positiveWord (C.code a))*FreeGroup.of targetX^(e a)*
      (FreeGroup.mk (positiveWord (C.code a)))⁻¹:=by
  rw [prefixGenerator,centralWord_mk,FreeGroup.mk_eq_of]

theorem prefixLift_letter (C:PrefixFamily G)(e:G→ℕ)(a:G×Bool):
    prefixLift C e (FreeGroup.mk [a])=
      FreeGroup.mk (positiveWord (C.code a.1))*FreeGroup.mk (centralWord e a)*
      (FreeGroup.mk (positiveWord (C.code a.1)))⁻¹:=by
  rcases a with ⟨a,s⟩
  cases s
  · rw [FreeGroup.mk_eq_inv_of,(prefixLift C e).map_inv,prefixLift,FreeGroup.lift_apply_of,prefixGenerator,centralWord_flip_mk]
    group
  · rw [FreeGroup.mk_eq_of,prefixLift,FreeGroup.lift_apply_of,prefixGenerator]

/-- Exact retained reduced transition form, before any abstract length
argument. Consecutive same-label powers are concatenated, not discarded. -/
def encodedTail (C:PrefixFamily G)(e:G→ℕ)(a:G×Bool):
    SignedWord G→SignedWord TargetLetter
  | []=>centralWord e a++FreeGroup.invRev (positiveWord (C.code a.1))
  | b::bs=>centralWord e a++transitionWord (C.code a.1) (C.code b.1)++encodedTail C e b bs

def encodedWord (C:PrefixFamily G)(e:G→ℕ):SignedWord G→SignedWord TargetLetter
  | []=>[]
  | a::as=>positiveWord (C.code a.1)++encodedTail C e a as

theorem encodedTail_head (C:PrefixFamily G)(e:G→ℕ)(he:∀g,0<e g)(a:G×Bool)(w:SignedWord G):
    (encodedTail C e a w).head?=some (targetX,a.2):=by
  cases w with
  | nil=>rw [encodedTail,List.head?_append_of_ne_nil _ (centralWord_nonempty e he a),centralWord_head e he]
  | cons b bs=>
    rw [encodedTail,List.append_assoc,List.head?_append_of_ne_nil _ (centralWord_nonempty e he a),centralWord_head e he]

theorem encodedTail_mk (C:PrefixFamily G)(e:G→ℕ)(a:G×Bool)(w:SignedWord G):
    FreeGroup.mk (encodedTail C e a w)=
      (FreeGroup.mk (positiveWord (C.code a.1)))⁻¹*prefixLift C e (FreeGroup.mk (a::w)):=by
  induction w generalizing a with
  | nil=>
    rw [encodedTail,←FreeGroup.mul_mk,←FreeGroup.inv_mk,prefixLift_letter]
    group
  | cons b bs ih =>
    rw [encodedTail,←FreeGroup.mul_mk,←FreeGroup.mul_mk,transitionWord_mk,ih b]
    rw [show a::b::bs=[a]++(b::bs) from rfl,←FreeGroup.mul_mk,(prefixLift C e).map_mul,prefixLift_letter]
    group

theorem encodedWord_mk (C:PrefixFamily G)(e:G→ℕ)(w:SignedWord G):
    FreeGroup.mk (encodedWord C e w)=prefixLift C e (FreeGroup.mk w):=by
  cases w with
  | nil=>rfl
  | cons a as=>rw [encodedWord,←FreeGroup.mul_mk,encodedTail_mk];group

theorem sameLetter_sameSign {a b:G×Bool}(he:a.1=b.1)(h:b≠flipLetter a):a.2=b.2:=by
  rcases a with ⟨a,s⟩;rcases b with ⟨b,t⟩
  dsimp at he;subst b
  cases s <;> cases t <;> simp_all [flipLetter]

/-- If the source is reduced, the explicit encoded word is already
reduced. This proves that code transition accounting is actual word length. -/
theorem encodedTail_clean (C:PrefixFamily G)(e:G→ℕ)(he:∀g,0<e g)
    (a:G×Bool)(w:SignedWord G)(h:cleanWord (a::w)):
    cleanWord (encodedTail C e a w):=by
  induction w generalizing a with
  | nil=>
    rw [encodedTail]
    apply cleanWord_append (centralWord_clean _ _) (cleanWord_invRev _ (positiveWord_clean _))
    intro u hu v hv
    rw [centralWord_last e he] at hu
    rw [invRev_positive_head,C.ending] at hv
    have hu':u=(targetX,a.2):=(Option.mem_some_iff.mp hu).symm
    have hv':v=(targetY,false):=(Option.mem_some_iff.mp hv).symm
    subst u;subst v
    simp [flipLetter,targetX,targetY]
  | cons b bs ih =>
    have hb:cleanWord (b::bs):=h.tail
    have hn:b≠flipLetter a:=(List.isChain_cons_cons.mp h).1
    have ht:=ih b hb
    rw [encodedTail]
    by_cases hab:a.1=b.1
    · rw [hab,transitionWord_self,List.append_nil]
      apply cleanWord_append (centralWord_clean _ _) ht
      intro u hu v hv
      rw [centralWord_last e he] at hu
      rw [encodedTail_head C e he] at hv
      have hu':u=(targetX,a.2):=(Option.mem_some_iff.mp hu).symm
      have hv':v=(targetX,b.2):=(Option.mem_some_iff.mp hv).symm
      subst u;subst v
      have hs:=sameLetter_sameSign hab hn
      rw [←hs]
      cases a.2 <;> simp [flipLetter]
    · obtain ⟨hh,hl⟩:=transitionWord_boundaries _ _ (C.prefixFree _ _ hab)
        (C.prefixFree _ _ (fun h=>hab h.symm)) (C.ending _) (C.ending _)
      have hne:transitionWord (C.code a.1) (C.code b.1)≠[]:=by
        intro z;rw [z] at hh;contradiction
      apply cleanWord_append (cleanWord_append (centralWord_clean _ _) (transitionWord_clean _ _) ?_) ht
      · intro u hu v hv
        rw [List.getLast?_append_of_ne_nil _ hne,hl] at hu
        rw [encodedTail_head C e he] at hv
        have hu':u=(targetY,true):=(Option.mem_some_iff.mp hu).symm
        have hv':v=(targetX,b.2):=(Option.mem_some_iff.mp hv).symm
        subst u;subst v
        simp [flipLetter,targetX,targetY]
      · intro u hu v hv
        rw [centralWord_last e he] at hu
        rw [hh] at hv
        have hu':u=(targetX,a.2):=(Option.mem_some_iff.mp hu).symm
        have hv':v=(targetY,false):=(Option.mem_some_iff.mp hv).symm
        subst u;subst v
        simp [flipLetter,targetX,targetY]

theorem encodedWord_clean (C:PrefixFamily G)(e:G→ℕ)(he:∀g,0<e g)
    (w:SignedWord G)(h:cleanWord w):cleanWord (encodedWord C e w):=by
  cases w with
  | nil=>exact List.isChain_nil
  | cons a as=>
    rw [encodedWord]
    apply cleanWord_append (positiveWord_clean _) (encodedTail_clean C e he a as h)
    intro u hu v hv
    rw [positiveWord_last,C.ending] at hu
    rw [encodedTail_head C e he] at hv
    have hu':u=(targetY,true):=(Option.mem_some_iff.mp hu).symm
    have hv':v=(targetX,a.2):=(Option.mem_some_iff.mp hv).symm
    subst u;subst v
    simp [flipLetter,targetX,targetY]

/-- Exact nonexponent length overhead, including every surviving
transition and both endpoint prefixes. -/
def tailOverhead (C:PrefixFamily G)(a:G×Bool):SignedWord G→ℕ
  | []=>(C.code a.1).length
  | b::bs=>(transitionWord (C.code a.1) (C.code b.1)).length+tailOverhead C b bs

def codeOverhead (C:PrefixFamily G):SignedWord G→ℕ
  | []=>0
  | a::as=>(C.code a.1).length+tailOverhead C a as

theorem encodedTail_length (C:PrefixFamily G)(e:G→ℕ)(a:G×Bool)(w:SignedWord G):
    (encodedTail C e a w).length=((a::w).map fun b=>e b.1).sum+tailOverhead C a w:=by
  induction w generalizing a with
  | nil=>simp [encodedTail,centralWord,tailOverhead,positiveWord]
  | cons b bs ih=>simp [encodedTail,centralWord,tailOverhead,ih b];omega

theorem encodedWord_length (C:PrefixFamily G)(e:G→ℕ)(w:SignedWord G):
    (encodedWord C e w).length=(w.map fun b=>e b.1).sum+codeOverhead C w:=by
  cases w with
  | nil=>rfl
  | cons a as=>simp [encodedWord,codeOverhead,encodedTail_length,positiveWord];omega

theorem prefixLift_norm (C:PrefixFamily G)(e:G→ℕ)(he:∀g,0<e g)(g:FreeGroup G):
    FreeGroup.norm (prefixLift C e g)=(g.toWord.map fun b=>e b.1).sum+codeOverhead C g.toWord:=by
  have H:=encodedWord_mk C e g.toWord
  rw [FreeGroup.mk_toWord] at H
  rw [←H,norm_mk_clean _ (encodedWord_clean C e he _ (toWord_cleanWord g)),encodedWord_length]

/-- Actual faithful embedding: no nonempty reduced source word can lose
a positive central exponent. -/
theorem prefixLift_injective (C:PrefixFamily G)(e:G→ℕ)(he:∀g,0<e g):
    Function.Injective (prefixLift C e):=by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have H:=prefixLift_norm C e he g
  rw [hg,FreeGroup.norm_one] at H
  have hz:(g.toWord.map fun b=>e b.1).sum=0:=by omega
  have hw:g.toWord=[]:=by
    cases h:g.toWord with
    | nil=>rfl
    | cons a as =>
      rw [h,List.map_cons,List.sum_cons] at hz
      have hp:=he a.1
      omega
  exact FreeGroup.norm_eq_zero.mp (by rw [FreeGroup.norm,hw];rfl)

end R587
