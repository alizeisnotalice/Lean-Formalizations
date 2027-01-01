module
public import Gap.Core.Heat.Coefficients
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Eigenpolynomials in the normalized power basis -/

@[expose] public noncomputable section
open Finset
namespace YauGap.Heat

variable {n l j : ℕ}

def dual (n l j : ℕ) : ℝ :=
  if j ≤ l then (coef n l l)⁻¹ * ∏ i ∈ Ico j l, rate n (i+1) / (rate n i - rate n l)
  else 0

theorem dual_vanish (n : ℕ) (h : l < j) : dual n l j = 0 := ite_eq_right (not_le.mpr h)

theorem dual_diag (n l : ℕ) : dual n l l = (coef n l l)⁻¹ := by simp [dual]

theorem dual_step (n : ℕ) (h : j < l) :
    dual n l j = (rate n (j+1) / (rate n j - rate n l)) * dual n l (j+1) := by
  rw [dual, ite_eq_left h.le, dual, ite_eq_left (show j+1 ≤ l from h), prod_eq_prod_Ico_succ_bot h]
  ring

theorem dual_rate (hn : 0 < n) (l j : ℕ) :
    (rate n j - rate n l) * dual n l j = rate n (j+1) * dual n l (j+1) := by
  rcases lt_trichotomy j l with h|h|h
  · have hne := sub_ne_zero.mpr ((rate_strict hn) h).ne
    rw [dual_step n h]
    field_simp
  · subst j
    rw [sub_self, zero_mul, dual_vanish n (by omega), mul_zero]
  · rw [dual_vanish n h, dual_vanish n (show l < j+1 by omega), mul_zero, mul_zero]

theorem dual_step_bound (hn : 0 < n) (h : j < l) :
    |rate n (j+1) / (rate n j - rate n l)| ≤ (2 * (l:ℝ) + n + 1) ^ 2 := by
  rw [abs_div, abs_of_nonneg (rate_nonneg _ _), abs_sub_comm,
    abs_of_pos (sub_pos.mpr ((rate_strict hn) h))]
  refine (div_le_self (rate_nonneg _ _) (rate_gap hn h)).trans ?_
  apply (rate_upper hn (j+1)).trans
  have h1 : (j:ℝ) + 1 ≤ l := by exact_mod_cast h
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) l]

theorem dual_bound_aux (hn : 0 < n) (h : j ≤ l) :
    |dual n l j| ≤ (2 * (l:ℝ) + n + 1) ^ (l + 2*(l-j)) := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [dual_diag, abs_of_pos (inv_pos.mpr (coef_pos n le_rfl)), Nat.sub_self, mul_zero, add_zero]
    exact inv_diag_le n l
  | of_succ j h ih =>
    rw [dual_step n h, abs_mul, show l + 2 * (l-j) = 2 + (l + 2 * (l-(j+1))) by omega, pow_add]
    exact mul_le_mul (dual_step_bound hn h) ih (abs_nonneg _) (by positivity)

theorem dual_bound (hn : 0 < n) (l j : ℕ) :
    |dual n l j| ≤ (2 * (l:ℝ) + n + 1) ^ (3*l) := by
  rcases le_or_gt j l with he|he
  · exact (dual_bound_aux hn he).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) l])
        (by omega))
  · rw [dual_vanish n he, abs_zero]
    positivity

end YauGap.Heat
