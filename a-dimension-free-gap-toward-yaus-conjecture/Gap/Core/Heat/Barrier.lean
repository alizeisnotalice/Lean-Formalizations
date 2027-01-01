module
public import Gap.Core.Heat.Comparison

/-! # Time barriers for the Jacobi moment recurrence -/

@[expose] public noncomputable section
namespace YauGap.Heat
variable {n : ℕ} {t : ℝ}

def bar (n j : ℕ) (t : ℝ) : ℝ := (j:ℝ) / (n + (j:ℝ) * t)

@[simp] theorem bar_zero (n : ℕ) (t : ℝ) : bar n 0 t = 0 := by simp [bar]
@[simp] theorem bar_initial (n j : ℕ) : bar n j 0 = (j:ℝ) / n := by simp [bar]

theorem bar_nonneg (n j : ℕ) (ht : 0 ≤ t) : 0 ≤ bar n j t := by unfold bar; positivity

theorem bar_le_time (hn : 0 < n) (j : ℕ) (ht : 0 < t) :
    bar n j t ≤ 1/t := by
  rw [bar, div_le_div_iff₀ (by positivity) ht]
  simp

theorem bar_le_initial (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n j t ≤ (j:ℝ)/n :=
  div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_add_of_nonneg_right (by positivity))

theorem bar_deriv (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    HasDerivAt (bar n j) (-(bar n j t)^2) t := by
  unfold bar
  have hd := ((hasDerivAt_id' t).const_mul (j:ℝ)).const_add (n:ℝ)
  convert (hasDerivAt_const t (j:ℝ)).div hd (by positivity) using 1
  rw [div_pow]
  ring

theorem bar_diff (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n (j+1) t - bar n j t =
      (n:ℝ) / ((n + ((j:ℝ)+1) * t) * (n + (j:ℝ)*t)) := by
  unfold bar
  push_cast
  field_simp
  ring

theorem bar_mono (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n j t ≤ bar n (j+1) t := by
  apply sub_nonneg.mp
  rw [bar_diff hn j ht]
  positivity

theorem bar_lt_rate (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n (j+1) t < rate n (j+1) := by
  apply (bar_le_initial hn (j+1) ht).trans_lt
  unfold rate
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  push_cast
  nlinarith [show (0:ℝ) < n by positivity, show 0 ≤ (n:ℝ) * j by positivity]

theorem bar_margin (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    (((j:ℝ)+1)^2 / n) ≤ rate n (j+1) - bar n (j+1) t / 2 := by
  apply le_trans _ (sub_le_sub_left (div_le_div_of_nonneg_right (bar_le_initial hn (j+1) ht)
    (by norm_num : (0:ℝ) ≤ 2)) (rate n (j+1)))
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [rate]
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem bar_inequality (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n (j+1) t ^ 2 ≤
      (rate n (j+1) - bar n (j+1) t / 2) * (bar n (j+1) t - bar n j t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (bar_margin hn j ht)
    (sub_nonneg.mpr (bar_mono hn j ht)))
  rw [bar_diff hn j ht, bar]
  push_cast
  field_simp
  nlinarith

theorem bar_upper (hn : 0 < n) (j : ℕ) (ht : 0 ≤ t) :
    bar n (j+1) t ^ 2 ≤ rate n (j+1) * (bar n (j+1) t - bar n j t) :=
  (bar_inequality hn j ht).trans (mul_le_mul_of_nonneg_right
    (sub_le_self _ (div_nonneg (bar_nonneg _ _ ht) (by norm_num))) (sub_nonneg.mpr (bar_mono hn j ht)))

end YauGap.Heat
