module
public import R587.ActualCircleWordDecoding
public import R587.ActualGroupSupport
@[expose] public section
noncomputable section
namespace R587
open Set

def bIntPowerWord (z:ℤ):SignedWord TargetLetter:=
  List.replicate z.natAbs (targetY,decide (0≤z))

theorem bIntPowerWord_clean (z:ℤ):cleanWord (bIntPowerWord z):=by
  apply List.isChain_replicate_of_rel
  by_cases h:0≤z <;> simp [h,flipLetter]

theorem bIntPowerWord_mem {z:ℤ}{a:TargetLetter×Bool}(ha:a∈bIntPowerWord z):
    a=(targetY,decide (0≤z)):=List.eq_of_mem_replicate ha

theorem bIntPowerWord_mk (z:ℤ):FreeGroup.mk (bIntPowerWord z)=(FreeGroup.of targetY)^z:=by
  cases z with
  | ofNat n=>
    simp [bIntPowerWord]
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [List.replicate_succ,show (targetY,true)::List.replicate n (targetY,true)=[(targetY,true)]++List.replicate n (targetY,true) from rfl,
        ←FreeGroup.mul_mk,FreeGroup.mk_eq_of,ih,pow_succ']
  | negSucc n=>
    have hr:FreeGroup.mk (List.replicate (n+1) (targetY,false))=(FreeGroup.of targetY)⁻¹^(n+1):=by
      generalize n+1=m
      induction m with
      | zero=>rfl
      | succ m ih=>
        rw [List.replicate_succ,show (targetY,false)::List.replicate m (targetY,false)=[(targetY,false)]++List.replicate m (targetY,false) from rfl,
          ←FreeGroup.mul_mk,FreeGroup.mk_eq_inv_of,ih,pow_succ']
    simpa [bIntPowerWord,zpow_negSucc,inv_pow] using hr

def circleConjugate (i:ℕ):FreeGroup TargetLetter:=
  (FreeGroup.of targetY)^i*FreeGroup.of targetX*((FreeGroup.of targetY)^i)⁻¹

theorem circleConjugate_zpow (i:ℕ)(m:ℤ):
    circleConjugate i ^ m=(FreeGroup.of targetY)^i*(FreeGroup.of targetX)^m*((FreeGroup.of targetY)^i)⁻¹:=by
  change (MulAut.conj ((FreeGroup.of targetY)^i) (FreeGroup.of targetX))^m=_
  rw [←map_zpow]
  rfl

/-- Arbitrary ordered indices, not merely the special ascending product
in the test: the intervening signed b-powers record genuinely distinct
adjacent conjugate factors. -/
def conjugateWordFrom (p:ℕ):List (ℕ×ℤ)→SignedWord TargetLetter
  | []=>bIntPowerWord (-(p:ℤ))
  | (i,m)::w=>bIntPowerWord ((i:ℤ)-p)++aPowerWord m++conjugateWordFrom i w

theorem conjugateWordFrom_mk (p:ℕ)(w:List (ℕ×ℤ)):
    FreeGroup.mk (conjugateWordFrom p w)=
      ((FreeGroup.of targetY)^p)⁻¹*(w.map (fun a=>circleConjugate a.1 ^ a.2)).prod:=by
  induction w generalizing p with
  | nil=>simp [conjugateWordFrom,bIntPowerWord_mk,zpow_neg]
  | cons a w ih=>
    rcases a with ⟨i,m⟩
    simp only [conjugateWordFrom,←FreeGroup.mul_mk,bIntPowerWord_mk,aPowerWord_mk,ih,List.map_cons,List.prod_cons,circleConjugate_zpow,zpow_sub,zpow_natCast]
    group

theorem conjugateWordFrom_head (p:ℕ)(w:List (ℕ×ℤ))
    (h:∀a∈w.head?,a.1≠p):
    ∀y∈(conjugateWordFrom p w).head?,y.1=targetY:=by
  intro y hy
  cases w with
  | nil=>
    have hm:y∈bIntPowerWord (-(p:ℤ)):=List.mem_of_mem_head? hy
    exact congrArg Prod.fst (bIntPowerWord_mem hm)
  | cons a w=>
    rcases a with ⟨i,m⟩
    have hne:i≠p:=h (i,m) (by simp)
    have hn:((i:ℤ)-p).natAbs≠0:=by
      intro hz
      apply hne
      exact_mod_cast (sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz))
    have hb:bIntPowerWord ((i:ℤ)-p)≠[]:=by
      simpa [bIntPowerWord] using hn
    have hy':y∈(bIntPowerWord ((i:ℤ)-p)).head?:=by
      unfold conjugateWordFrom at hy
      rw [List.append_assoc,List.head?_append_of_ne_nil _ hb] at hy
      exact hy
    exact congrArg Prod.fst (bIntPowerWord_mem (List.mem_of_mem_head? hy'))

theorem conjugateWordFrom_clean (p:ℕ)(w:List (ℕ×ℤ))
    (hm:∀a∈w,a.2≠0)(hd:w.IsChain (fun a b=>a.1≠b.1)):
    cleanWord (conjugateWordFrom p w):=by
  induction w generalizing p with
  | nil=>exact bIntPowerWord_clean _
  | cons a w ih=>
    rcases a with ⟨i,m⟩
    have hd':w.IsChain (fun a b:ℕ×ℤ=>a.1≠b.1):=(List.isChain_cons.mp hd).2
    have hTail:=ih i (fun b hb=>hm b (List.mem_cons_of_mem _ hb)) hd'
    have hhead:∀a∈w.head?,a.1≠i:=by
      intro a ha
      have H:∀b∈w.head?,i≠b.1:=(List.isChain_cons.mp hd).1
      exact (H a ha).symm
    have hT_head:=conjugateWordFrom_head i w hhead
    have ha_ne:aPowerWord m≠[]:=by
      simp [aPowerWord,Int.natAbs_eq_zero,hm (i,m) (by simp)]
    unfold conjugateWordFrom
    rw [List.append_assoc]
    apply cleanWord_append (bIntPowerWord_clean _) (cleanWord_append (aPowerWord_clean _) hTail ?_)
    · intro x hx y hy he
      have hx':x.1=targetY:=congrArg Prod.fst (bIntPowerWord_mem (List.mem_of_mem_getLast? hx))
      have hy':y.1=targetX:=by
        have hy₀:y∈(aPowerWord m).head?:=by
          rwa [List.head?_append_of_ne_nil _ ha_ne] at hy
        exact congrArg Prod.fst (aPowerWord_mem (List.mem_of_mem_head? hy₀))
      have he':y.1=x.1:=by simpa only [flipLetter] using congrArg Prod.fst he
      rw [hx',hy'] at he'
      contradiction
    · intro x hx y hy he
      have hx':x.1=targetX:=congrArg Prod.fst (aPowerWord_mem (List.mem_of_mem_getLast? hx))
      have hy':y.1=targetY:=hT_head y hy
      have he':y.1=x.1:=by simpa only [flipLetter] using congrArg Prod.fst he
      rw [hx',hy'] at he'
      contradiction

theorem conjugateWordFrom_nonempty (p:ℕ)(w:List (ℕ×ℤ))(hne:w≠[])
    (hm:∀a∈w,a.2≠0):conjugateWordFrom p w≠[]:=by
  cases w with
  | nil=>contradiction
  | cons a w=>
    rcases a with ⟨i,m⟩
    simp [conjugateWordFrom,aPowerWord,Int.natAbs_eq_zero,hm (i,m) (by simp)]

theorem circleConjugate_product_nonidentity (w:List (ℕ×ℤ))(hne:w≠[])
    (hm:∀a∈w,a.2≠0)(hd:w.IsChain (fun a b=>a.1≠b.1)):
    (w.map (fun a=>circleConjugate a.1^a.2)).prod≠1:=by
  intro he
  have H:=conjugateWordFrom_mk 0 w
  rw [he,pow_zero,inv_one,one_mul] at H
  have hN:=norm_mk_clean _ (conjugateWordFrom_clean 0 w hm hd)
  rw [H] at hN
  have hz:(conjugateWordFrom 0 w).length=0:=by simpa [FreeGroup.norm] using hN.symm
  exact conjugateWordFrom_nonempty 0 w hne hm (List.length_eq_zero_iff.mp hz)

end R587
