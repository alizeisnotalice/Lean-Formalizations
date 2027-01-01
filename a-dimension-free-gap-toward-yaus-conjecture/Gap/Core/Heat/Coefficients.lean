module
public import Gap.Core.Heat.Parameters

/-! # The finite-to-infinite triangular coefficients -/

@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace YauGap.Heat

variable {n N l : ℕ}

def coef (n N l : ℕ) : ℝ :=
  ∏ j ∈ range l, ((N:ℝ) - j) / (N + ((n:ℝ) + 1 + j))

@[simp] theorem coef_zero (n N : ℕ) : coef n N 0 = 1 := by simp [coef]

theorem coef_succ (n N l : ℕ) : coef n N (l+1) =
    coef n N l * (((N:ℝ) - l) / (N + ((n:ℝ) + 1 + l))) :=
  prod_range_succ _ _

theorem coef_vanish (n : ℕ) (h : N < l) : coef n N l = 0 := by
  unfold coef
  exact prod_eq_zero (mem_range.mpr h) (by rw [sub_self,zero_div])

theorem coef_pos (n : ℕ) (h : l ≤ N) : 0 < coef n N l := by
  apply prod_pos
  intro i hi
  have h1 : (i:ℝ) < N := by exact_mod_cast (mem_range.mp hi).trans_le h
  exact div_pos (sub_pos.mpr h1) (by positivity)

theorem coef_nonneg (n N l : ℕ) : 0 ≤ coef n N l := by
  rcases le_or_gt l N with he|he
  · exact (coef_pos n he).le
  · rw [coef_vanish n he]

theorem coef_le_one (n N l : ℕ) : coef n N l ≤ 1 := by
  induction l with
  | zero => simp
  | succ j ih =>
    rw [coef_succ]
    apply le_trans (mul_le_of_le_one_right (coef_nonneg n N j) _) ih
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) j]

theorem coef_floor (n : ℕ) (h : l ≤ N) :
    ((2 * (N:ℝ) + n + 1)⁻¹) ^ l ≤ coef n N l := by
  induction l with
  | zero => simp
  | succ j ih =>
    have hj : (j:ℝ) + 1 ≤ N := by exact_mod_cast h
    rw [pow_succ, coef_succ]
    refine mul_le_mul (ih (by omega)) ?_ (by positivity) (coef_nonneg _ _ _)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 ≤ (N:ℝ) - j := by linarith
    exact mul_le_mul h1 (by linarith) (by positivity) (by linarith)

theorem inv_diag_le (n l : ℕ) :
    (coef n l l)⁻¹ ≤ (2 * (l:ℝ) + n + 1) ^ l := by
  rw [← inv_le_inv₀ (by positivity) (inv_pos.mpr (coef_pos n le_rfl)), inv_inv, ← inv_pow]
  exact coef_floor n le_rfl

theorem coef_shift (n N l : ℕ) :
    ((N:ℝ)+1-l) * (N+1+(n:ℝ)+l) * coef n (N+1) l =
      ((N:ℝ)+1) * (N+1+(n:ℝ)) * coef n N l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [coef_succ, coef_succ]
    push_cast
    calc
      _ = (((N:ℝ)+1-l) * (N+1+(n:ℝ)+l) * coef n (N+1) l) *
            (((N:ℝ) - l) / (N + ((n:ℝ)+1+l))) := by field_simp; ring
      _ = _ := by rw [ih]; ring

theorem coef_rate (n N l : ℕ) :
    (rate n (N+1) - rate n l) * coef n (N+1) l = rate n (N+1) * coef n N l := by
  rw [rate_diff, rate, div_mul_eq_mul_div, div_mul_eq_mul_div]
  push_cast
  rw [add_comm (n:ℝ) ((N:ℝ)+1), coef_shift]

theorem coef_limit (n l : ℕ) : Tendsto (fun N => coef n N l) atTop (𝓝 1) := by
  induction l with
  | zero => simp
  | succ j ih =>
    have hg : Tendsto (fun N : ℕ => (N:ℝ) + ((n:ℝ) + 1 + j)) atTop atTop :=
      tendsto_atTop_mono (fun N => le_add_of_nonneg_right (by positivity))
        tendsto_natCast_atTop_atTop
    have hd := (tendsto_natCast_div_add_atTop ((n:ℝ) + 1 + j)).sub
      ((tendsto_const_nhds (x := (j:ℝ))).div_atTop hg)
    simpa only [coef_succ, sub_div, sub_zero, mul_one] using ih.mul hd

end YauGap.Heat
