module

public import Mathlib

@[expose] public section

/-!
Finite path budget in Carleson's recursively sliced equiareal quilt.
Blasco–Pott, Ark. Mat. 43 (2005), §2, gives the classical construction
with superincreasing binary cut depths. This module only develops its exact
finite shape tree and a recurrence estimate. It does not assume, or yet prove,
the geometric quilt, independence of its digit tests, or Hardy interpolation.
-/
namespace R466.CD
noncomputable section

def remainingDepth (n : ℕ) : ℕ := 2^n - 1

lemma remainingDepth_succ (n : ℕ) :
    remainingDepth (n+1) = 2^n + remainingDepth n := by
  unfold remainingDepth
  rw [pow_succ]
  have h : 0 < (2 : ℕ)^n := pow_pos (by decide) _
  omega

/-- A full orientation history is a binary encoding of the x depth. -/
def shape : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n+1, h => (if h 0 then 2^n else 0) + shape n (Fin.tail h)

lemma shape_lt (n : ℕ) (h : Fin n → Bool) : shape n h < 2^n := by
  induction n with
  | zero => simp [shape]
  | succ n IH =>
    simp only [shape,pow_succ]
    have htail := IH (Fin.tail h)
    split <;> omega

lemma shape_injective (n : ℕ) : Function.Injective (shape n) := by
  induction n with
  | zero =>
    intro f g he
    funext i
    exact Fin.elim0 i
  | succ n IH =>
    intro f g he
    have hf := shape_lt n (Fin.tail f)
    have hg := shape_lt n (Fin.tail g)
    have hhead : f 0 = g 0 := by
      simp only [shape] at he
      cases h₁ : f 0 <;> cases h₂ : g 0 <;> simp_all <;> omega
    have ht : shape n (Fin.tail f) = shape n (Fin.tail g) := by
      simp only [shape,hhead] at he
      omega
    have htail := IH ht
    funext i
    exact Fin.cases hhead (fun j => congrFun htail j) i

lemma shape_surjective (n : ℕ) (p : ℕ) (hp : p < 2^n) :
    ∃ h : Fin n → Bool, shape n h = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => false,?_⟩
    simpa [shape] using (show p = 0 by simpa using hp).symm
  | succ n IH =>
    by_cases h : p < 2^n
    · obtain ⟨v,hv⟩ := IH p h
      refine ⟨Fin.cons false v,?_⟩
      simp [shape,hv]
    · have hn : p - 2^n < 2^n := by
        rw [pow_succ] at hp
        omega
      obtain ⟨v,hv⟩ := IH (p-2^n) hn
      refine ⟨Fin.cons true v,?_⟩
      simp only [shape,Fin.cons_zero,if_true,Fin.tail_cons,hv]
      omega

/-- Upper bound on the expected number of terminal histories fitting an
outer prefix box. A previously fixed parity test costs at most one; an unread
test costs one half. This recursion is an exact mathematical upper envelope, not
an asserted model of the random geometry. -/
def prefixBudget : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ
  | 0,x,y,i,j => if i ≤ x ∧ j ≤ y then 1 else 0
  | n+1,x,y,i,j =>
      (if x+2^n ≤ i then 1 else 1/2) * prefixBudget n (x+2^n) y i j +
      (if y+2^n ≤ j then 1 else 1/2) * prefixBudget n x (y+2^n) i j

lemma prefixBudget_nonneg (n x y i j : ℕ) : 0 ≤ prefixBudget n x y i j := by
  induction n generalizing x y with
  | zero => simp [prefixBudget]; split <;> norm_num
  | succ n IH =>
    simp only [prefixBudget]
    exact add_nonneg
      (mul_nonneg (by split <;> norm_num) (IH _ _))
      (mul_nonneg (by split <;> norm_num) (IH _ _))

lemma prefixBudget_zero (n x y i j : ℕ)
    (h : x + remainingDepth n < i ∨ y + remainingDepth n < j) :
    prefixBudget n x y i j = 0 := by
  induction n generalizing x y with
  | zero =>
    simp only [remainingDepth,pow_zero,Nat.sub_self,add_zero] at h
    have hn : ¬(i ≤ x ∧ j ≤ y) := by omega
    simp [prefixBudget,hn]
  | succ n IH =>
    simp only [remainingDepth_succ] at h
    have hpow : (0:ℕ) < 2^n := pow_pos (by decide) _
    have hx : (x+2^n)+remainingDepth n < i ∨ y+remainingDepth n < j := by omega
    have hy : x+remainingDepth n < i ∨ (y+2^n)+remainingDepth n < j := by omega
    simp [prefixBudget,IH _ _ hx,IH _ _ hy]

/-- The central prefix-box packing bound. If an x parity has already been
fixed, the y child cannot reach the required x-depth (and conversely). If
both children can fit, both have unread parity tests. -/
theorem prefixBudget_le_one (n x y i j : ℕ) : prefixBudget n x y i j ≤ 1 := by
  induction n generalizing x y with
  | zero =>
    simp only [prefixBudget]
    split <;> norm_num
  | succ n IH =>
    have hpow : (0:ℕ) < 2^n := pow_pos (by decide) _
    by_cases hx : x+2^n ≤ i
    · have hz : prefixBudget n x (y+2^n) i j = 0 :=
        prefixBudget_zero _ _ _ _ _ (Or.inl (by unfold remainingDepth; omega))
      simpa [prefixBudget,hx,hz] using IH (x+2^n) y
    · by_cases hy : y+2^n ≤ j
      · have hz : prefixBudget n (x+2^n) y i j = 0 :=
          prefixBudget_zero _ _ _ _ _ (Or.inr (by unfold remainingDepth; omega))
        simpa [prefixBudget,hy,hz] using IH x (y+2^n)
      · simp only [prefixBudget,if_neg hx,if_neg hy]
        linarith [IH (x+2^n) y, IH x (y+2^n)]

/-- Exact scalar critical branching recurrence, to be connected below to
independent digit tests on the geometric full binary tree. -/
def survival : ℕ → ℝ
  | 0 => 1
  | n+1 => survival n - (survival n)^2/4

lemma survival_mem (n : ℕ) : survival n ∈ Set.Icc (0:ℝ) 1 := by
  induction n with
  | zero => norm_num [survival]
  | succ n IH =>
    rcases IH with ⟨h₀,h₁⟩
    change 0 ≤ survival n - (survival n)^2/4 ∧ survival n - (survival n)^2/4 ≤ 1
    constructor
    · nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
    · nlinarith [sq_nonneg (survival n)]

lemma survival_le (n : ℕ) : survival n ≤ 4 / ((n:ℝ)+4) := by
  induction n with
  | zero => norm_num [survival]
  | succ n IH =>
    have hden : 0 < (n:ℝ)+4 := by positivity
    have hden' : 0 < (n:ℝ)+5 := by positivity
    have hcap : 4 / ((n:ℝ)+4) ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
    have hmem := survival_mem n
    have hmono : survival n - (survival n)^2/4 ≤
        4/((n:ℝ)+4) - (4/((n:ℝ)+4))^2/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr IH)
        (show 0 ≤ 4-(4/((n:ℝ)+4)+survival n) by linarith [hmem.2])]
    have hstep : 4/((n:ℝ)+4) - (4/((n:ℝ)+4))^2/4 ≤ 4/((n:ℝ)+5) := by
      field_simp [hden.ne',hden'.ne']
      nlinarith
    simp only [survival,Nat.cast_succ] 
    convert hmono.trans hstep using 1 <;> ring

end
end R466.CD
