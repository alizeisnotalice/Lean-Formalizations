module
public import R587.ActualCircleWordEncoding
@[expose] public section
noncomputable section
namespace R587
open FreeGroup

/-- Scan actual signed letters and emit one exponent at each positive b.
A zero exponent therefore survives as a separate entry. -/
def circleRead (acc:ℤ):SignedWord TargetLetter→List ℤ
  | []=>[]
  | a::as=>if a.1=targetX then
      circleRead (acc+(if a.2 then 1 else -1)) as
    else acc::circleRead 0 as

theorem circleRead_a_replicate (acc:ℤ)(s:Bool)(m:ℕ)(w:SignedWord TargetLetter):
    circleRead acc (List.replicate m (targetX,s)++w)=
      circleRead (acc+(m:ℤ)*(if s then 1 else -1)) w:=by
  induction m generalizing acc with
  | zero=>simp
  | succ m ih=>
    simp only [List.replicate_succ,List.cons_append,circleRead,if_pos rfl]
    rw [ih]
    congr 1
    push_cast
    ring

theorem circleRead_aPowerWord (z acc:ℤ)(w:SignedWord TargetLetter):
    circleRead acc (aPowerWord z++w)=circleRead (acc+z) w:=by
  rw [aPowerWord,circleRead_a_replicate]
  congr 1
  cases z <;> simp <;> omega

theorem circleRead_word (zs:List ℤ):circleRead 0 (circleWord zs)=zs:=by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>
    rw [circleWord,List.append_assoc,circleRead_aPowerWord,zero_add]
    simp [circleRead,targetX,targetY,ih]

theorem circleWord_injective : Function.Injective circleWord:=fun _ _ h=>by
  simpa only [circleRead_word] using congrArg (circleRead 0) h

theorem circleGroupWord_injective :
    Function.Injective (fun zs=>FreeGroup.mk (circleWord zs)):=by
  intro zs ws h
  apply circleWord_injective
  have H:=congrArg FreeGroup.toWord h
  simpa only [FreeGroup.toWord_mk,cleanWord_reduce _ (circleWord_clean _)] using H

theorem circleMarkedWord_group {k:ℕ}(N:ℕ)(i j:Fin k)(zs:List ℤ):
    FreeGroup.mk (circleMarkedWord N i j zs)=
      (FreeGroup.of targetY)^(N-(i.val+1))*FreeGroup.mk (circleWord zs)*
      (FreeGroup.of targetY)^(j.val+1):=by
  rw [circleMarkedWord,←FreeGroup.mul_mk,←FreeGroup.mul_mk,bPowerWord_mk,bPowerWord_mk]

theorem circleMarkedWord_injective {k:ℕ}(N:ℕ)(i j:Fin k):
    Function.Injective (fun zs=>FreeGroup.mk (circleMarkedWord N i j zs)):=by
  intro zs ws h
  apply circleGroupWord_injective
  change FreeGroup.mk (circleMarkedWord N i j zs)=FreeGroup.mk (circleMarkedWord N i j ws) at h
  rw [circleMarkedWord_group,circleMarkedWord_group,mul_left_inj,mul_right_inj] at h
  exact h

/-- Actual circle-conjugate product, indexed starting at zero. -/
def conjugatePowers (a:ℕ):List ℤ→FreeGroup TargetLetter
  | []=>1
  | z::zs=>(FreeGroup.of targetY)^a*(FreeGroup.of targetX)^z*
      ((FreeGroup.of targetY)^a)⁻¹*conjugatePowers (a+1) zs

theorem circleWord_group_cons (z:ℤ)(zs:List ℤ):
    FreeGroup.mk (circleWord (z::zs))=
      (FreeGroup.of targetX)^z*FreeGroup.of targetY*FreeGroup.mk (circleWord zs):=by
  rw [circleWord,←FreeGroup.mul_mk,←FreeGroup.mul_mk,aPowerWord_mk,FreeGroup.mk_eq_of]

/-- Product of freely conjugated factors, followed by b^n, is the exact
unmodulated b-separated word, with no cancellation of a-power data. -/
theorem conjugatePowers_word (a:ℕ)(zs:List ℤ):
    conjugatePowers a zs*(FreeGroup.of targetY)^(a+zs.length)=
      (FreeGroup.of targetY)^a*FreeGroup.mk (circleWord zs):=by
  induction zs generalizing a with
  | nil=>simp [conjugatePowers,circleWord];rfl
  | cons z zs ih=>
    simp only [conjugatePowers,List.length_cons,circleWord_group_cons]
    rw [show a+(zs.length+1)=a+1+zs.length by omega]
    rw [mul_assoc _ (conjugatePowers (a+1) zs),ih,pow_succ]
    group

theorem conjugatePowers_zero_word (zs:List ℤ):
    conjugatePowers 0 zs*(FreeGroup.of targetY)^zs.length=FreeGroup.mk (circleWord zs):=by
  simpa using conjugatePowers_word 0 zs

end R587
