module

public import R466.ActualCDQuiltLabels

@[expose] public section

/-! Connect the recursively split digit law and literal bit cylinders. -/
namespace R466.CD
noncomputable section
open Classical

lemma splitWord_list (n : ℕ) (a : DigitWord (n+1)) :
    List.ofFn a = (List.ofFn (splitWord n a).1 ++ [(splitWord n a).2.1]) ++
      List.ofFn (splitWord n a).2.2 := by
  let s := remainingDepth n
  have hs := remainingDepth_double n
  apply List.ext_getElem
  · simp [hs]
    omega
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    by_cases hi : i < s
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simpa using hi),
        List.getElem_ofFn]
      rfl
    · by_cases he : i = s
      · rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by simpa using hi)]
        simp only [List.length_ofFn,show i-remainingDepth n=0 by omega,List.getElem_singleton]
        congr 1
        exact Fin.ext he
      · rw [List.getElem_append_right (by simp; omega),List.getElem_ofFn]
        congr 1
        exact Fin.ext (by simp; omega)

lemma prefix_iff_prefix_left {α : Type} {a b c : List α} (h : a.length ≤ b.length) :
    a <+: b++c ↔ a <+: b := by
  constructor
  · exact fun hp => List.prefix_of_prefix_length_le hp (List.prefix_append b c) h
  · exact fun hp => List.prefix_append_of_prefix hp

lemma prefixWord_eq (n : ℕ) (a b : DigitWord n) (c : Bool) :
    List.ofFn a ++ [true] = List.ofFn b ++ [c] ↔ a=b ∧ c=true := by
  constructor
  · intro h
    obtain ⟨ha,hc⟩ := List.append_inj h (by simp)
    exact ⟨List.ofFn_injective ha,by simpa using hc.symm⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- A labelled rectangle really is the product prefix cylinder, not just a
coincidental event with the same cardinality. -/
theorem labelAlive_iff_prefix (n : ℕ) (z : DigitSquare n) (l : QuiltLabel n) :
    labelAlive n z l = true ↔
      (bitCell n l).1 <+: List.ofFn z.1 ∧ (bitCell n l).2 <+: List.ofFn z.2 := by
  induction n with
  | zero => simp [labelAlive,bitCell]
  | succ n IH =>
    rcases l with ⟨o,w,c⟩
    have hx := splitWord_list n z.1
    have hy := splitWord_list n z.2
    have hd := bitCell_depth_le n c
    cases o with
    | false =>
      simp only [labelAlive,bitCell,Bool.false_eq_true,if_false,Bool.and_eq_true_iff,
        decide_eq_true_eq,Prod.fst,Prod.snd]
      change ((splitWord n z.2).2.1 = true ∧ (splitWord n z.2).1 = w) ∧
        labelAlive n ((splitWord n z.1).1,(splitWord n z.2).2.2) c = true ↔ _
      rw [IH, hx, hy]
      rw [prefix_iff_prefix_left (show (bitCell n c).1.length ≤
        (List.ofFn (splitWord n z.1).1 ++ [(splitWord n z.1).2.1]).length by
          simp; omega)]
      -- the x-prefix has length at most the low block, so middle/high are irrelevant
      rw [prefix_iff_prefix_left (a:=(bitCell n c).1)
        (b:=List.ofFn (splitWord n z.1).1) (c:=[(splitWord n z.1).2.1]) (by simpa using hd.1)]
      rw [List.prefix_append_inj_of_length_eq (s₁:=List.ofFn w++[true])
        (s₂:=List.ofFn (splitWord n z.2).1++[(splitWord n z.2).2.1]) (by simp),prefixWord_eq]
      tauto
    | true =>
      simp only [labelAlive,bitCell,if_true,Bool.and_eq_true_iff,
        decide_eq_true_eq,Prod.fst,Prod.snd]
      change ((splitWord n z.1).2.1 = true ∧ (splitWord n z.1).1 = w) ∧
        labelAlive n ((splitWord n z.1).2.2,(splitWord n z.2).1) c = true ↔ _
      rw [IH,hx,hy]
      rw [prefix_iff_prefix_left (show (bitCell n c).2.length ≤
        (List.ofFn (splitWord n z.2).1 ++ [(splitWord n z.2).2.1]).length by
          simp; omega)]
      rw [prefix_iff_prefix_left (a:=(bitCell n c).2)
        (b:=List.ofFn (splitWord n z.2).1) (c:=[(splitWord n z.2).2.1]) (by simpa using hd.2)]
      rw [List.prefix_append_inj_of_length_eq (s₁:=List.ofFn w++[true])
        (s₂:=List.ofFn (splitWord n z.1).1++[(splitWord n z.1).2.1]) (by simp),prefixWord_eq]
      tauto

/-- Exact union test of the finite quilt by actual bit-cylinder membership. -/
theorem digitAlive_iff_union (n : ℕ) (z : DigitSquare n) :
    digitAlive n z = true ↔ ∃ l : QuiltLabel n,
      (bitCell n l).1 <+: List.ofFn z.1 ∧ (bitCell n l).2 <+: List.ofFn z.2 := by
  rw [digitAlive_iff_exists_label]
  exact exists_congr fun l => labelAlive_iff_prefix n z l

end
end R466.CD
