module
public import R587.ActualIntegerSelector
@[expose] public section
noncomputable section
namespace R587
open FreeGroup

/-- A signed a-power, including the identity at exponent zero. -/
def aPowerWord (z:ℤ):SignedWord TargetLetter:=
  List.replicate z.natAbs (targetX,decide (0≤z))

def bPowerWord (m:ℕ):SignedWord TargetLetter:=
  List.replicate m (targetY,true)

theorem aPowerWord_clean (z:ℤ):cleanWord (aPowerWord z):=by
  apply List.isChain_replicate_of_rel
  by_cases h:0≤z <;> simp [h,flipLetter]

theorem bPowerWord_clean (m:ℕ):cleanWord (bPowerWord m):=by
  apply List.isChain_replicate_of_rel
  simp [flipLetter]

theorem aPowerWord_mem {z:ℤ}{a:TargetLetter×Bool}(ha:a∈aPowerWord z):
    a=(targetX,decide (0≤z)):=List.eq_of_mem_replicate ha

theorem bPowerWord_mem {m:ℕ}{a:TargetLetter×Bool}(ha:a∈bPowerWord m):
    a=(targetY,true):=List.eq_of_mem_replicate ha

theorem aPowerWord_mk (z:ℤ):FreeGroup.mk (aPowerWord z)=(FreeGroup.of targetX)^z:=by
  cases z with
  | ofNat n=>
    simp [aPowerWord]
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [List.replicate_succ,show (targetX,true)::List.replicate n (targetX,true)=[(targetX,true)]++List.replicate n (targetX,true) from rfl,
        ←FreeGroup.mul_mk,FreeGroup.mk_eq_of,ih,pow_succ']
  | negSucc n=>
    have hr:FreeGroup.mk (List.replicate (n+1) (targetX,false))=(FreeGroup.of targetX)⁻¹^(n+1):=by
      generalize n+1=m
      induction m with
      | zero=>rfl
      | succ m ih=>
        rw [List.replicate_succ,show (targetX,false)::List.replicate m (targetX,false)=[(targetX,false)]++List.replicate m (targetX,false) from rfl,
          ←FreeGroup.mul_mk,FreeGroup.mk_eq_inv_of,ih,pow_succ']
    simpa [aPowerWord,zpow_negSucc,inv_pow] using hr

theorem bPowerWord_mk (m:ℕ):FreeGroup.mk (bPowerWord m)=(FreeGroup.of targetY)^m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    unfold bPowerWord at *
    rw [List.replicate_succ,show (targetY,true)::List.replicate m (targetY,true)=[(targetY,true)]++List.replicate m (targetY,true) from rfl,
      ←FreeGroup.mul_mk,FreeGroup.mk_eq_of,ih,pow_succ']

/-- Every individual positive b marker remains even when an a-power is
zero. This gives the actual unmodulated word length, not a translated
Fourier symbol. -/
def circleWord : List ℤ→SignedWord TargetLetter
  | []=>[]
  | z::zs=>aPowerWord z++[(targetY,true)]++circleWord zs

theorem circleWord_length (zs:List ℤ):(circleWord zs).length=zs.length+(zs.map Int.natAbs).sum:=by
  induction zs with
  | nil=>rfl
  | cons z zs ih=>simp [circleWord,aPowerWord,ih];omega

theorem circleWord_letters (zs:List ℤ):∀a∈circleWord zs,a.1=targetX∨a=(targetY,true):=by
  induction zs with
  | nil=>simp [circleWord]
  | cons z zs ih=>
    intro a ha
    simp only [circleWord,List.mem_append,List.mem_singleton] at ha
    rcases ha with (h|h)|h
    · exact Or.inl (congrArg Prod.fst (aPowerWord_mem h))
    · exact Or.inr h
    · exact ih a h

theorem circleWord_clean (zs:List ℤ):cleanWord (circleWord zs):=by
  induction zs with
  | nil=>exact List.isChain_nil
  | cons z zs ih=>
    rw [circleWord]
    apply cleanWord_append (cleanWord_append (aPowerWord_clean z) (List.IsChain.singleton _) ?_) ih
    · intro a ha b hb H
      have ha':a=(targetY,true):=by
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at ha
        simpa using (Option.mem_some_iff.mp ha).symm
      have h:=circleWord_letters zs b (List.mem_of_mem_head? hb)
      subst a
      rw [show flipLetter (targetY,true)=(targetY,false) from rfl] at H
      subst b
      rcases h with h|h
      · simp [targetX,targetY] at h
      · simp at h
    · intro a ha b hb H
      have ha':a=(targetX,decide (0≤z)):=aPowerWord_mem (List.mem_of_mem_getLast? ha)
      have hb':b=(targetY,true):=by simpa using (Option.mem_some_iff.mp hb).symm
      rw [ha',hb'] at H
      have hx:=congrArg Prod.fst H
      simp [flipLetter,targetX,targetY] at hx

theorem circleWord_append_b_clean (zs:List ℤ)(l r:ℕ):
    cleanWord (bPowerWord l++circleWord zs++bPowerWord r):=by
  apply cleanWord_append (cleanWord_append (bPowerWord_clean l) (circleWord_clean zs) ?_) (bPowerWord_clean r)
  · intro a ha b hb H
    have b':b=(targetY,true):=bPowerWord_mem (List.mem_of_mem_head? hb)
    have hm:=List.mem_of_mem_getLast? ha
    rw [List.mem_append] at hm
    rcases hm with hm|hm
    · rw [bPowerWord_mem hm,b'] at H
      simp [flipLetter] at H
    · rcases circleWord_letters zs a hm with h|h
      · have hx:=congrArg Prod.fst H
        rw [b',show (flipLetter a).1=a.1 from rfl,h] at hx
        simp [targetX,targetY] at hx
      · rw [h,b'] at H
        simp [flipLetter] at H
  · intro a ha b hb H
    have ha':a=(targetY,true):=bPowerWord_mem (List.mem_of_mem_getLast? ha)
    have h:=circleWord_letters zs b (List.mem_of_mem_head? hb)
    rw [ha',show flipLetter (targetY,true)=(targetY,false) from rfl] at H
    subst b
    rcases h with h|h
    · simp [targetX,targetY] at h
    · simp at h

/-- Physical matrix-entry word after multiplying by b^(N-i) and b^j.
The paper uses one-based i,j, represented by Fin k plus one. -/
def circleMarkedWord (N:ℕ){k:ℕ}(i j:Fin k)(zs:List ℤ):SignedWord TargetLetter:=
  bPowerWord (N-(i.val+1))++circleWord zs++bPowerWord (j.val+1)

theorem circle_marked_length {N k:ℕ}(hN:k≤N)(i j:Fin k)(zs:List ℤ):
    FreeGroup.norm (FreeGroup.mk (circleMarkedWord N i j zs))=
      N-(i.val+1)+(j.val+1)+zs.length+(zs.map Int.natAbs).sum:=by
  unfold circleMarkedWord
  rw [norm_mk_clean _ (circleWord_append_b_clean _ _ _)]
  simp [bPowerWord,circleWord_length]
  omega

theorem circle_ball_selector {N k:ℕ}(hN:k≤N)(i j:Fin k)(zs:List ℤ):
    FreeGroup.mk (circleMarkedWord N i j zs)∈freeWordBall 2 N ↔
      (zs.length + (zs.map Int.natAbs).sum + j.val ≤ i.val) := by
  rw [mem_freeWordBall,circle_marked_length hN]
  omega

end R587
