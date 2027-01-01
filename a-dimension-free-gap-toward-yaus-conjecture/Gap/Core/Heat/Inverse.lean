module
public import Gap.Core.Heat.Dual

/-! # Exact triangular inversion without an infinite orthogonal expansion -/

@[expose] public noncomputable section
open Finset
namespace YauGap.Heat
variable {n N j : ℕ}

def entry (n N j : ℕ) := ∑ l ∈ range (N+1), coef n N l * dual n l j

theorem entry_diagonal (n N : ℕ) : entry n N N = 1 := by
  rw [entry, sum_range_succ, dual_diag, mul_inv_cancel₀ (coef_pos n le_rfl).ne',
    sum_eq_zero, zero_add]
  exact fun l hl => by rw [dual_vanish n (mem_range.mp hl), mul_zero]

theorem entry_vanish (n : ℕ) (h : N < j) : entry n N j = 0 := by
  apply sum_eq_zero
  intro l hl
  rw [dual_vanish n ((Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt h), mul_zero]

theorem entry_step (hn : 0 < n) (N j : ℕ) :
    (rate n (N+1) - rate n j) * entry n (N+1) j + rate n (j+1) * entry n (N+1) (j+1) =
      rate n (N+1) * entry n N j := by
  have he : entry n N j = ∑ l ∈ range (N+1+1), coef n N l * dual n l j := by
    rw [sum_range_succ, coef_vanish n (show N < N+1 by omega), zero_mul, add_zero]
    rfl
  rw [he, entry, entry, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  calc
    _ = (rate n j - rate n l) * dual n l j * coef n (N+1) l +
        (rate n (N+1) - rate n j) * (coef n (N+1) l * dual n l j) := by
      rw [dual_rate hn l j]
      ring
    _ = ((rate n (N+1) - rate n l) * coef n (N+1) l) * dual n l j := by ring
    _ = _ := by rw [coef_rate]; ring

theorem entry_eq (hn : 0 < n) (N : ℕ) : ∀ j, entry n N j = if j = N then 1 else 0 := by
  induction N with
  | zero =>
    intro j
    rcases j with _|j
    · simp [entry_diagonal]
    · simp [entry_vanish n (Nat.zero_lt_succ j)]
  | succ N ih =>
    intro j
    rcases le_or_gt j (N+1) with hj|hj
    · induction hj using Nat.decreasingInduction with
      | self => simp [entry_diagonal]
      | of_succ j hj hnext =>
        have he := entry_step hn N j
        rw [ih j,hnext] at he
        rw [ite_eq_right hj.ne]
        apply (mul_eq_zero.mp (show (rate n (N+1) - rate n j) * entry n (N+1) j = 0 from ?_)).resolve_left
        · exact sub_ne_zero.mpr ((rate_strict hn) hj).ne'
        · by_cases h : j = N
          · subst j
            simp only [↓reduceIte] at he
            linarith only [he]
          · simpa [h] using he
    · simp [entry_vanish n hj,hj.ne']

def transform (n l : ℕ) (F : ℕ → ℝ) : ℝ := ∑ j ∈ range (l+1), dual n l j * F j

theorem transform_extend (n : ℕ) (F : ℕ → ℝ) {l N : ℕ} (hl : l ≤ N) :
    transform n l F = ∑ j ∈ range (N+1), dual n l j * F j := by
  apply sum_subset (range_mono (Nat.succ_le_succ hl))
  intro j _ hj
  rw [dual_vanish n (show l < j by simp only [mem_range] at hj; omega), zero_mul]

theorem invert (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) :
    (∑ l ∈ range (N+1), coef n N l * transform n l F) = F N := by
  calc
    _ = ∑ l ∈ range (N+1), ∑ j ∈ range (N+1), coef n N l * (dual n l j * F j) := by
      apply sum_congr rfl
      intro l hl
      rw [transform_extend n F (Nat.le_of_lt_succ (mem_range.mp hl)), mul_sum]
    _ = ∑ j ∈ range (N+1), entry n N j * F j := by
      rw [sum_comm]
      simp only [entry, sum_mul, mul_assoc]
    _ = _ := by simp [entry_eq hn, ite_mul]

end YauGap.Heat
