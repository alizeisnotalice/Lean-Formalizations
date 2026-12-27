module

public import R466.ActualCDQuiltTree

@[expose] public section

/-!
Exact independent digit splitting for the classical equiareal quilt.
At each node two disjoint middle bits select the two edge orientations. The
two children receive disjoint residual digit blocks (crossed between x and y).
All equalities below concern finite uniform counting, not simulated frequencies.
-/
namespace R466.CD
noncomputable section
open Classical

lemma remainingDepth_double (n : ℕ) :
    remainingDepth (n+1) = 2 * remainingDepth n + 1 := by
  rw [remainingDepth_succ]
  have hpow : (0:ℕ) < 2^n := pow_pos (by decide) _
  unfold remainingDepth
  omega

abbrev DigitWord (n : ℕ) := Fin (remainingDepth n) → Bool
abbrev DigitSquare (n : ℕ) := DigitWord n × DigitWord n

/-- Exact bijective split: low block, middle bit, high block. -/
def splitWord (n : ℕ) : DigitWord (n+1) ≃ DigitWord n × Bool × DigitWord n := by
  let s := remainingDepth n
  have hs : remainingDepth (n+1) = 2*s+1 := remainingDepth_double n
  exact
    { toFun := fun a =>
        ((fun i => a ⟨i.val,by omega⟩),a ⟨s,by omega⟩,
          fun i => a ⟨s+1+i.val,by omega⟩)
      invFun := fun b i =>
        if hi : i.val < s then b.1 ⟨i.val,hi⟩ else
        if he : i.val = s then b.2.1 else b.2.2 ⟨i.val-(s+1),by have hlt : i.val < 2*s+1 := Nat.lt_of_lt_of_eq i.isLt hs; omega⟩
      left_inv := by
        intro a
        funext i
        dsimp
        by_cases hi : i.val < s
        · rw [dif_pos hi]
        · rw [dif_neg hi]
          by_cases he : i.val = s
          · rw [dif_pos he]
            congr 1
            exact Fin.ext he.symm
          · rw [dif_neg he]
            congr 1
            exact Fin.ext (by change s+1+(i.val-(s+1))=i.val; omega)
      right_inv := by
        rintro ⟨l,c,r⟩
        apply Prod.ext
        · funext i
          dsimp
          rw [dif_pos i.isLt]
        · apply Prod.ext
          · dsimp
            rw [dif_neg (by omega),dif_pos rfl]
          · funext i
            dsimp
            rw [dif_neg (by omega),dif_neg (by omega)]
            congr 1
            exact Fin.ext (by change s+1+i.val-(s+1)=i.val; omega) }

/-- The x-oriented child has high x and low y bits; the y-oriented
child has low x and high y. This bijection supplies genuine independence. -/
def splitSquare (n : ℕ) : DigitSquare (n+1) ≃
    (Bool × DigitSquare n) × (Bool × DigitSquare n) where
  toFun z :=
    let x := splitWord n z.1
    let y := splitWord n z.2
    ((x.2.1,(x.2.2,y.1)),(y.2.1,(x.1,y.2.2)))
  invFun w := ((splitWord n).symm (w.2.2.1,w.1.1,w.1.2.1),
                 (splitWord n).symm (w.1.2.2,w.2.1,w.2.2.2))
  left_inv z := by simp
  right_inv w := by simp

/-- Actual digit survival, recursively consuming all digits. -/
def digitAlive : (n : ℕ) → DigitSquare n → Bool
  | 0, _ => true
  | n+1,z =>
    let w := splitSquare n z
    (w.1.1 && digitAlive n w.1.2) || (w.2.1 && digitAlive n w.2.2)

noncomputable def goodCount {X : Type} [Fintype X] (f : X → Bool) : ℕ :=
  Fintype.card {x : X // f x = true}

noncomputable def goodProbability {X : Type} [Fintype X] (f : X → Bool) : ℝ :=
  (goodCount f : ℝ) / Fintype.card X

lemma countGood_equiv {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → Bool) : goodCount (fun x => f (e x)) = goodCount f := by
  unfold goodCount
  exact Fintype.card_congr
    { toFun := fun x => ⟨e x.val,x.property⟩
      invFun := fun y => ⟨e.symm y.val,by simpa using y.property⟩
      left_inv := by intro x; apply Subtype.ext; simp
      right_inv := by intro x; apply Subtype.ext; simp }

lemma probGood_equiv {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f : Y → Bool) :
    goodProbability (fun x => f (e x)) = goodProbability f := by
  unfold goodProbability
  rw [countGood_equiv e f,Fintype.card_congr e]

lemma countGood_and {X Y : Type} [Fintype X] [Fintype Y] (f : X → Bool) (g : Y → Bool) :
    goodCount (fun z : X × Y => f z.1 && g z.2) = goodCount f * goodCount g := by
  unfold goodCount
  let e : {z : X × Y // (f z.1 && g z.2) = true} ≃
      ({x : X // f x = true} × {y : Y // g y = true}) :=
    { toFun := fun z => (⟨z.val.1,(Bool.and_eq_true_iff.mp z.property).1⟩,
                         ⟨z.val.2,(Bool.and_eq_true_iff.mp z.property).2⟩)
      invFun := fun z => ⟨(z.1.val,z.2.val),Bool.and_eq_true_iff.mpr ⟨z.1.property,z.2.property⟩⟩
      left_inv := by intro z; apply Subtype.ext; rfl
      right_inv := by intro z; apply Prod.ext <;> apply Subtype.ext <;> rfl }
  rw [Fintype.card_congr e,Fintype.card_prod]

lemma probGood_and {X Y : Type} [Fintype X] [Fintype Y] (f : X → Bool) (g : Y → Bool) :
    goodProbability (fun z : X × Y => f z.1 && g z.2) =
      goodProbability f * goodProbability g := by
  unfold goodProbability
  rw [countGood_and,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm]

lemma countGood_not {X : Type} [Fintype X] (f : X → Bool) :
    goodCount (fun x => ! f x) + goodCount f = Fintype.card X := by
  unfold goodCount
  let e : ({x : X // (!f x) = true} ⊕ {x : X // f x = true}) ≃ X :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : f x = true then Sum.inr ⟨x,h⟩ else Sum.inl ⟨x,by
        cases h' : f x <;> simp_all⟩
      left_inv := by
        intro z
        cases z with
        | inl a =>
          dsimp
          have h : f a.val ≠ true := by
            intro he
            have ha := a.property
            simp [he] at ha
          rw [dif_neg h]
        | inr a => dsimp; rw [dif_pos a.property]
      right_inv := by intro x; dsimp; split <;> rfl }
  rw [← Fintype.card_sum,Fintype.card_congr e]

lemma probGood_not {X : Type} [Fintype X] [Nonempty X] (f : X → Bool) :
    goodProbability (fun x => !f x) = 1 - goodProbability f := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (countGood_not f)
  push_cast at h
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold goodProbability
  field_simp [hp.ne']
  linarith

lemma probGood_or {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Bool) (g : Y → Bool) :
    goodProbability (fun z : X × Y => f z.1 || g z.2) =
      1 - (1-goodProbability f)*(1-goodProbability g) := by
  have hfun : (fun z : X × Y => f z.1 || g z.2) =
      (fun z => ! ((!f z.1) && (!g z.2))) := by
    funext z
    cases f z.1 <;> cases g z.2 <;> decide
  rw [hfun,probGood_not]
  have he := probGood_and (fun x => !f x) (fun y => !g y)
  change 1 - goodProbability (fun z : X × Y => (!f z.1) && (!g z.2)) = _
  rw [he,probGood_not f,probGood_not g]

lemma probGood_identity_bool : goodProbability (fun x : Bool => x) = 1/2 := by
  have e : {x : Bool // x = true} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨true,rfl⟩
      left_inv := by intro x; apply Subtype.ext; exact x.property.symm
      right_inv := by intro x; cases x; rfl }
  unfold goodProbability goodCount
  change (Fintype.card {x : Bool // x = true} : ℝ) / Fintype.card Bool = _
  rw [Fintype.card_congr e,Fintype.card_unit,Fintype.card_bool]
  norm_num

/-- True finite uniform digit law, not merely the scalar recurrence. -/
theorem digitAlive_probability (n : ℕ) : goodProbability (digitAlive n) = survival n := by
  induction n with
  | zero =>
    change goodProbability (fun _ : DigitSquare 0 => true) = 1
    unfold goodProbability goodCount
    have e : {z : DigitSquare 0 // true = true} ≃ DigitSquare 0 :=
      {toFun := Subtype.val, invFun := fun z => ⟨z,rfl⟩,
       left_inv := by intro z; rfl, right_inv := by intro z; rfl}
    change (Fintype.card {z : DigitSquare 0 // true = true} : ℝ) / Fintype.card (DigitSquare 0) = 1
    rw [Fintype.card_congr e]
    apply div_self
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := DigitSquare 0)))
  | succ n IH =>
    let a (z : Bool × DigitSquare n) := z.1 && digitAlive n z.2
    change goodProbability (fun z => (fun w =>
      a w.1 || a w.2) (splitSquare n z)) = _
    rw [probGood_equiv (splitSquare n) (fun w => a w.1 || a w.2),probGood_or a a]
    have ha : goodProbability a = survival n / 2 := by
      unfold a
      rw [probGood_and (fun x : Bool => x) (digitAlive n),probGood_identity_bool,IH]
      ring
    rw [ha]
    simp only [survival]
    ring

end
end R466.CD
