module

public import R466.ActualCDQuiltDigits

@[expose] public section

/-!
Literal finite labels of the equal-area Carleson quilt.
Each label specifies an orientation, an unrestricted initial digit block, the
retained middle bit, and its child. The two orientations are kept distinct by
their superincreasing terminal depths.
-/
namespace R466.CD
noncomputable section
open Classical

def QuiltLabel : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × DigitWord n × QuiltLabel n

instance quiltLabelFintype (n : ℕ) : Fintype (QuiltLabel n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n IH =>
    letI : Fintype (QuiltLabel n) := IH
    exact inferInstanceAs (Fintype (Bool × DigitWord n × QuiltLabel n))

def bitCell : (n : ℕ) → QuiltLabel n → List Bool × List Bool
  | 0, _ => ([],[])
  | n+1,l =>
    let c := bitCell n l.2.2
    let p := List.ofFn l.2.1 ++ [true]
    if l.1 then (p++c.1,c.2) else (c.1,p++c.2)

lemma prefixWord_length (n : ℕ) (w : DigitWord n) :
    (List.ofFn w ++ [true]).length = 2^n := by
  rw [List.length_append,List.length_ofFn]
  change remainingDepth n + 1 = 2^n
  unfold remainingDepth
  have hp : (0 : ℕ) < 2^n := pow_pos (by decide) _
  omega

lemma bitCell_totalLength (n : ℕ) (l : QuiltLabel n) :
    (bitCell n l).1.length + (bitCell n l).2.length = remainingDepth n := by
  induction n with
  | zero => simp [bitCell,remainingDepth]
  | succ n IH =>
    rcases l with ⟨b,w,c⟩
    have hc := IH c
    have hw := prefixWord_length n w
    simp only [bitCell]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.fst,Prod.snd,List.length_append]
    all_goals simp only [List.length_append] at hw; rw [remainingDepth_succ]; omega

lemma bitCell_depth_le (n : ℕ) (l : QuiltLabel n) :
    (bitCell n l).1.length ≤ remainingDepth n ∧
      (bitCell n l).2.length ≤ remainingDepth n := by
  have h := bitCell_totalLength n l
  omega

lemma bitCell_injective (n : ℕ) : Function.Injective (bitCell n) := by
  induction n with
  | zero =>
    intro a b h
    change (a : Unit) = (b : Unit)
    exact @Subsingleton.elim Unit inferInstance a b
  | succ n IH =>
    intro a b h
    rcases a with ⟨o,u,c⟩
    rcases b with ⟨o',v,c'⟩
    have hc := (bitCell_depth_le n c).1
    have hc' := (bitCell_depth_le n c').1
    have hpow : (0:ℕ) < 2^n := pow_pos (by decide) _
    have hu := prefixWord_length n u
    have hv := prefixWord_length n v
    simp only [List.length_append] at hu hv
    have ho : o = o' := by
      have hx := congrArg (fun z : List Bool × List Bool => z.1.length) h
      cases o <;> cases o' <;> simp only [bitCell,Bool.false_eq_true,if_false,if_true,
        Prod.fst,List.length_append,prefixWord_length] at hx ⊢ <;>
        unfold remainingDepth at hc hc' <;> omega
    subst o'
    cases o with
    | false =>
      simp only [bitCell,Bool.false_eq_true,if_false,Prod.mk.injEq] at h
      obtain ⟨hp,ht⟩ := List.append_inj h.2 (by rw [prefixWord_length,prefixWord_length])
      obtain ⟨huv,_⟩ := List.append_inj hp (by simp)
      have huv' : u = v := List.ofFn_injective huv
      have hh : bitCell n c = bitCell n c' := Prod.ext h.1 ht
      rw [huv',IH hh]
    | true =>
      simp only [bitCell,if_true,Prod.mk.injEq] at h
      obtain ⟨hp,ht⟩ := List.append_inj h.1 (by rw [prefixWord_length,prefixWord_length])
      obtain ⟨huv,_⟩ := List.append_inj hp (by simp)
      have huv' : u = v := List.ofFn_injective huv
      have hh : bitCell n c = bitCell n c' := Prod.ext ht h.2
      rw [huv',IH hh]

lemma quiltLabel_card (n : ℕ) : Fintype.card (QuiltLabel n) = 2^remainingDepth n := by
  induction n with
  | zero => change Fintype.card Unit = 2^remainingDepth 0; norm_num [remainingDepth,Fintype.card_unique]
  | succ n IH =>
    change Fintype.card (Bool × DigitWord n × QuiltLabel n) = _
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,IH,
      remainingDepth_double]
    rw [pow_add,show 2*remainingDepth n = remainingDepth n+remainingDepth n by omega,pow_add]
    ring

/-- Each terminal label covers a cylinder of mass 2^{-S}; the sum of the
actual labelled rectangle masses is exactly one, since labels are injective. -/
theorem labelled_mass_one (n : ℕ) :
    (∑ l : QuiltLabel n, (2:ℝ)⁻¹ ^ ((bitCell n l).1.length+(bitCell n l).2.length)) = 1 := by
  simp_rw [bitCell_totalLength]
  simp [quiltLabel_card,inv_pow]

/-- Membership in the actual recursive digit cylinder associated to a label. -/
def labelAlive : (n : ℕ) → DigitSquare n → QuiltLabel n → Bool
  | 0, _, _ => true
  | n+1,z,l =>
    let w := splitSquare n z
    let edge := if l.1 then w.1 else w.2
    let pre := if l.1 then (splitWord n z.1).1 else (splitWord n z.2).1
    edge.1 && decide (pre = l.2.1) && labelAlive n edge.2 l.2.2

theorem digitAlive_iff_exists_label (n : ℕ) (z : DigitSquare n) :
    digitAlive n z = true ↔ ∃ l : QuiltLabel n, labelAlive n z l = true := by
  induction n with
  | zero =>
    constructor
    · intro _; exact ⟨(),rfl⟩
    · intro _; rfl
  | succ n IH =>
    constructor
    · intro h
      simp only [digitAlive,Bool.or_eq_true,Bool.and_eq_true_iff] at h
      rcases h with h|h
      · obtain ⟨l,hl⟩ := (IH _).mp h.2
        refine ⟨(true,(splitWord n z.1).1,l),?_⟩
        simp [labelAlive,h.1,hl]
      · obtain ⟨l,hl⟩ := (IH _).mp h.2
        refine ⟨(false,(splitWord n z.2).1,l),?_⟩
        simp [labelAlive,h.1,hl]
    · rintro ⟨⟨b,w,l⟩,h⟩
      cases b with
      | false =>
        simp only [labelAlive,Bool.false_eq_true,if_false,Bool.and_eq_true_iff,decide_eq_true_eq] at h
        simp only [digitAlive,Bool.or_eq_true,Bool.and_eq_true_iff]
        exact Or.inr ⟨h.1.1,(IH _).mpr ⟨l,h.2⟩⟩
      | true =>
        simp only [labelAlive,if_true,Bool.and_eq_true_iff,decide_eq_true_eq] at h
        simp only [digitAlive,Bool.or_eq_true,Bool.and_eq_true_iff]
        exact Or.inl ⟨h.1.1,(IH _).mpr ⟨l,h.2⟩⟩

end
end R466.CD
