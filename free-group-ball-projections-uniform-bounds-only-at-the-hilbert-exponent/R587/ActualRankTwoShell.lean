module
public import R587.ActualRankTwoTree
/-! ## R407.ActualWordBall -/

@[expose] public section
open scoped Pointwise
open Filter Topology
namespace R587
open FreeGroup Finset
noncomputable section

def wordShell : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => allChildren (wordShell n)

lemma mem_wordShell (n : ℕ) (w : FreeRankTwo) :
    w∈wordShell n ↔ w.norm=n := by
  induction n generalizing w with
  | zero => simp [wordShell,FreeGroup.norm_eq_zero]
  | succ n ih =>
    change w∈allChildren (wordShell n) ↔ w.norm=n+1
    rw [mem_allChildren]
    constructor
    · rintro ⟨u,hu,h⟩
      rw [child_norm h,(ih u).mp hu]
    · intro hw
      have hne : w≠1 := by
        intro he
        rw [he,FreeGroup.norm_one] at hw
        omega
      obtain ⟨u,hu⟩ := parent_exists hne
      have hn := child_norm hu
      exact ⟨u,(ih u).mpr (by omega),hu⟩

def wordBall : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => wordBall n ∪ wordShell (n+1)

lemma mem_wordBall (n : ℕ) (w : FreeRankTwo) :
    w∈wordBall n ↔ w.norm≤n := by
  induction n with
  | zero => simp [wordBall,FreeGroup.norm_eq_zero]
  | succ n ih =>
    simp only [wordBall,Finset.mem_union,ih,mem_wordShell]
    omega

lemma wordShell_card_succ (n : ℕ) :
    (wordShell (n+1)).card=4*3^n := by
  induction n with
  | zero =>
    change (allChildren {1}).card=_
    simp [allChildren_card]
  | succ n ih =>
    change (allChildren (wordShell (n+1))).card=_
    rw [allChildren_card,ih]
    have h : (1:FreeRankTwo) ∉ wordShell (n+1) := by simp [mem_wordShell]
    rw [if_neg h,add_zero,pow_succ]
    ring

theorem actual_wordBall_card (n : ℕ) :
    (wordBall n).card=2*3^n-1 := by
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    change (wordBall n ∪ wordShell (n+1)).card=_
    rw [Finset.card_union_of_disjoint,ih,wordShell_card_succ,pow_succ]
    · have : 0<3^n := by positivity
      omega
    · rw [Finset.disjoint_left]
      intro w hw hw'
      have h := (mem_wordBall n w).mp hw
      have h' := (mem_wordShell (n+1) w).mp hw'
      omega

lemma wordBall_nonempty (n : ℕ) : (wordBall n).Nonempty := ⟨1,(mem_wordBall n 1).mpr (by simp)⟩

lemma wordBall_mul (R n : ℕ) : wordBall R * wordBall n = wordBall (R+n) := by
  ext w
  rw [Finset.mem_mul,mem_wordBall]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have h := (mem_wordBall R u).mp hu
    have h' := (mem_wordBall n v).mp hv
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)
  · intro hw
    let L := w.toWord
    refine ⟨FreeGroup.mk (L.take R),?_,FreeGroup.mk (L.drop R),?_,?_⟩
    · rw [mem_wordBall]
      exact (FreeGroup.norm_mk_le).trans (by simp)
    · rw [mem_wordBall]
      apply (FreeGroup.norm_mk_le).trans
      simp [L]
      change w.toWord.length≤R+n at hw
      omega
    · rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]

lemma wordBall_one_mem (w : FreeRankTwo) :
    w∈wordBall 1 ↔ w=1 ∨ ∃ a : Letter,w=letter a := by
  rw [mem_wordBall]
  constructor
  · intro h
    cases hw : w.toWord with
    | nil => exact Or.inl (toWord_eq_nil_iff.mp hw)
    | cons a l =>
      have h' : l.length=0 := by
        unfold FreeGroup.norm at h
        rw [hw] at h
        simp only [List.length_cons] at h
        omega
      have hl : l=[] := List.length_eq_zero_iff.mp h'
      exact Or.inr ⟨a,FreeGroup.toWord_injective (by rw [hw,hl,toWord_letter])⟩
  · rintro (rfl | ⟨a,rfl⟩)
    · simp
    · rw [norm_letter]


end
end R587

end
