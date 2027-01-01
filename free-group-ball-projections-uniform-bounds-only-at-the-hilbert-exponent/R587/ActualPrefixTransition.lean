module
public import R587.PublicPaperVocabulary
public import R587.ActualWordReduction
@[expose] public section
noncomputable section
namespace R587
open FreeGroup
-- R587.TargetLetter is defined in the literal public mathematical vocabulary.
-- R587.targetX is defined in the literal public mathematical vocabulary.
def targetY:TargetLetter:=1

def commonLength {α:Type*}[DecidableEq α]:List α→List α→ℕ
  | a::as,b::bs=>if a=b then 1+commonLength as bs else 0
  | _,_=>0

theorem commonLength_le_left {α:Type*}[DecidableEq α](a b:List α):
    commonLength a b≤a.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [commonLength]
  | cons a as ih =>
    cases b with
    | nil=>simp [commonLength]
    | cons b bs=>
      have H:=ih bs
      by_cases h:a=b <;> simp [commonLength,h] <;> omega

theorem commonLength_le_right {α:Type*}[DecidableEq α](a b:List α):
    commonLength a b≤b.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [commonLength]
  | cons a as ih =>
    cases b with
    | nil=>simp [commonLength]
    | cons b bs=>
      have H:=ih bs
      by_cases h:a=b <;> simp [commonLength,h] <;> omega

theorem commonLength_self {α:Type*}[DecidableEq α](a:List α):
    commonLength a a=a.length:=by
  induction a with
  | nil=>rfl
  | cons a as ih=>simp [commonLength,ih,Nat.add_comm]

theorem commonLength_take_eq {α:Type*}[DecidableEq α](a b:List α):
    a.take (commonLength a b)=b.take (commonLength a b):=by
  induction a generalizing b with
  | nil=>cases b <;> simp [commonLength]
  | cons a as ih =>
    cases b with
    | nil=>simp [commonLength]
    | cons b bs=>
      by_cases h:a=b
      · subst b
        rw [commonLength,if_pos rfl,Nat.add_comm 1 (commonLength as bs)]
        simp [ih]
      · simp [commonLength,h]

theorem commonLength_firstDifferent {α:Type*}[DecidableEq α](a b:List α):
    ∀ x∈(a.drop (commonLength a b)).head?,∀y∈(b.drop (commonLength a b)).head?,x≠y:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [commonLength]
  | cons a as ih =>
    cases b with
    | nil=>simp [commonLength]
    | cons b bs=>
      by_cases h:a=b
      · subst b
        rw [commonLength,if_pos rfl,Nat.add_comm 1 (commonLength as bs)]
        simpa only [List.drop_succ_cons] using ih bs
      · simpa [commonLength,h] using h

theorem commonLength_lt_left_of_not_prefix {α:Type*}[DecidableEq α](a b:List α)
    (h:¬a<+:b):commonLength a b<a.length:=by
  have hb:=commonLength_le_left a b
  by_contra! z
  have he:commonLength a b=a.length:=le_antisymm hb z
  have hh:=commonLength_take_eq a b
  rw [he,List.take_length] at hh
  exact h (hh ▸ List.take_prefix _ _)

theorem commonLength_lt_right_of_not_prefix {α:Type*}[DecidableEq α](a b:List α)
    (h:¬b<+:a):commonLength a b<b.length:=by
  have hb:=commonLength_le_right a b
  by_contra! z
  have he:commonLength a b=b.length:=le_antisymm hb z
  have hh:=commonLength_take_eq a b
  rw [he,List.take_length] at hh
  exact h (hh.symm ▸ List.take_prefix _ _)

/-- Positive target prefix as actual signed word. -/
def positiveWord (w:List TargetLetter):SignedWord TargetLetter:=
  w.map fun x=>(x,true)

theorem positiveWord_clean (w:List TargetLetter):cleanWord (positiveWord w):=by
  induction w with
  | nil=>exact List.isChain_nil
  | cons a w ih=>
    cases w with
    | nil=>exact List.IsChain.singleton _
    | cons b bs=>exact List.isChain_cons_cons.mpr ⟨by simp [flipLetter],ih⟩

theorem positiveWord_append (a b:List TargetLetter):
    positiveWord (a++b)=positiveWord a++positiveWord b:=List.map_append

theorem positiveWord_length (a:List TargetLetter):
    (positiveWord a).length=a.length:=by simp [positiveWord]


theorem positiveWord_head (w:List TargetLetter):
    (positiveWord w).head?=w.head?.map (fun x=>(x,true)):=by
  cases w <;> rfl

theorem positiveWord_last (w:List TargetLetter):
    (positiveWord w).getLast?=w.getLast?.map (fun x=>(x,true)):=by
  rw [positiveWord,List.getLast?_map]

theorem invRev_positive_head (w:List TargetLetter):
    (FreeGroup.invRev (positiveWord w)).head?=w.getLast?.map (fun x=>(x,false)):=by
  rw [FreeGroup.invRev,List.head?_reverse,List.getLast?_map,positiveWord_last]
  cases w.getLast? <;> rfl

theorem invRev_positive_last (w:List TargetLetter):
    (FreeGroup.invRev (positiveWord w)).getLast?=w.head?.map (fun x=>(x,false)):=by
  rw [FreeGroup.invRev,List.getLast?_reverse,List.head?_map,positiveWord_head]
  cases w.head? <;> rfl

def transitionWord (a b:List TargetLetter):SignedWord TargetLetter:=
  let l:=commonLength a b
  FreeGroup.invRev (positiveWord (a.drop l))++positiveWord (b.drop l)

/-- On the actual target free group, common-code cancellation produces
precisely this transition word. -/
theorem transitionWord_mk (a b:List TargetLetter):
    FreeGroup.mk (transitionWord a b)=
      (FreeGroup.mk (positiveWord a))⁻¹*FreeGroup.mk (positiveWord b):=by
  let l:=commonLength a b
  have h:=commonLength_take_eq a b
  have hA : positiveWord a=positiveWord (a.take l)++positiveWord (a.drop l):=by
    rw [←positiveWord_append,List.take_append_drop]
  have hB : positiveWord b=positiveWord (a.take l)++positiveWord (b.drop l):=by
    rw [show a.take l=b.take l from h,←positiveWord_append,List.take_append_drop]
  rw [hA,hB,←FreeGroup.mul_mk,←FreeGroup.mul_mk]
  unfold transitionWord
  rw [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
  change (FreeGroup.mk (positiveWord (a.drop l)))⁻¹ * FreeGroup.mk (positiveWord (b.drop l)) = _
  group

theorem transitionWord_length (a b:List TargetLetter):
    (transitionWord a b).length=(a.length-commonLength a b)+(b.length-commonLength a b):=by
  simp [transitionWord,positiveWord,FreeGroup.invRev_length,List.length_drop]

theorem transitionWord_self (a:List TargetLetter):transitionWord a a=[]:=by
  simp [transitionWord,commonLength_self,positiveWord]

theorem transitionWord_clean (a b:List TargetLetter):cleanWord (transitionWord a b):=by
  unfold transitionWord
  apply cleanWord_append (cleanWord_invRev _ (positiveWord_clean _)) (positiveWord_clean _)
  intro x hx y hy
  have H:=commonLength_firstDifferent a b
  let l:=commonLength a b
  change x∈(FreeGroup.invRev (positiveWord (a.drop l))).getLast? at hx
  change y∈(positiveWord (b.drop l)).head? at hy
  cases ha:a.drop l with
  | nil=>simp [ha,positiveWord] at hx
  | cons u us =>
    cases hb:b.drop l with
    | nil=>simp [hb,positiveWord] at hy
    | cons v vs =>
      have hn:u≠v:=H u (by simp [l,ha]) v (by simp [l,hb])
      have hx':x=(u,false):=by
        rw [invRev_positive_last,ha] at hx
        exact (Option.mem_some_iff.mp hx).symm
      have hy':y=(v,true):=by
        rw [positiveWord_head,hb] at hy
        exact (Option.mem_some_iff.mp hy).symm
      subst x;subst y
      simp [flipLetter,hn.symm]

/-- Different positive prefix-free codes ending in y have surviving y⁻¹
and y on the two boundaries of their actual reduced transition. -/
theorem transitionWord_boundaries (a b:List TargetLetter)
    (ha:¬a<+:b)(hb:¬b<+:a)
    (hea:a.getLast?=some targetY)(heb:b.getLast?=some targetY):
    (transitionWord a b).head?=some (targetY,false) ∧
      (transitionWord a b).getLast?=some (targetY,true):=by
  let l:=commonLength a b
  have hla:=commonLength_lt_left_of_not_prefix a b ha
  have hlb:=commonLength_lt_right_of_not_prefix a b hb
  have hna:a.drop l≠[]:=by
    intro h
    have h':(a.drop l).length=0:=by rw [h];rfl
    rw [List.length_drop] at h'
    exact (Nat.sub_ne_zero_of_lt hla) h'
  have hnb:b.drop l≠[]:=by
    intro h
    have h':(b.drop l).length=0:=by rw [h];rfl
    rw [List.length_drop] at h'
    exact (Nat.sub_ne_zero_of_lt hlb) h'
  have halast:(a.drop l).getLast?=some targetY:=by
    rw [←List.getLast?_append_of_ne_nil (a.take l) hna,List.take_append_drop,hea]
  have hblast:(b.drop l).getLast?=some targetY:=by
    rw [←List.getLast?_append_of_ne_nil (b.take l) hnb,List.take_append_drop,heb]
  change (FreeGroup.invRev (positiveWord (a.drop l)) ++ positiveWord (b.drop l)).head?=some (targetY,false) ∧
    (FreeGroup.invRev (positiveWord (a.drop l)) ++ positiveWord (b.drop l)).getLast?=some (targetY,true)
  constructor
  · rw [List.head?_append_of_ne_nil]
    · rw [invRev_positive_head,halast];rfl
    · intro h
      have H:=congrArg List.length h
      simp [positiveWord,FreeGroup.invRev_length] at H
      exact (Nat.sub_ne_zero_of_lt hla) H
  · rw [List.getLast?_append_of_ne_nil]
    · rw [positiveWord_last,hblast];rfl
    · simpa [positiveWord] using hnb

end R587
