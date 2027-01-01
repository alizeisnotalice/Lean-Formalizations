module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

/-! # Zonal evolution on the sphere of radius √n

The spectral rates are for the negative Laplacian. In the shifted coordinate
r = (1 + ⟪x,y⟫/n)/2 the normalized powers satisfy a triangular heat equation.
-/

@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace YauGap.Heat

variable {n i j : ℕ}

def rate (n j : ℕ) : ℝ := (j:ℝ) * (n + (j:ℝ)) / n

@[simp] theorem rate_zero (n : ℕ) : rate n 0 = 0 := by simp [rate]

theorem rate_pos (hn : 0 < n) (hj : 0 < j) : 0 < rate n j := by
  unfold rate
  positivity

theorem rate_nonneg (n j : ℕ) : 0 ≤ rate n j := by unfold rate; positivity

theorem rate_diff (n i j : ℕ) :
    rate n j - rate n i = ((j:ℝ) - i) * (n + (j:ℝ) + i) / n := by
  unfold rate
  ring

theorem rate_gap (hn : 0 < n) (h : i < j) : 1 ≤ rate n j - rate n i := by
  have hi : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
  rw [rate_diff, le_div_iff₀ (by positivity), one_mul]
  exact le_trans (by rw [one_mul]; exact (le_add_of_nonneg_right (Nat.cast_nonneg j)).trans (le_add_of_nonneg_right (Nat.cast_nonneg i)) : (n:ℝ) ≤ 1 * (n + (j:ℝ) + i))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem rate_strict (hn : 0 < n) : StrictMono (rate n) :=
  fun _ _ h => sub_pos.mp (zero_lt_one.trans_le (rate_gap hn h))

theorem rate_quadratic (hn : 0 < n) (j : ℕ) : (j:ℝ)^2 / n ≤ rate n j := by
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [(show 0 ≤ (j:ℝ)*n by positivity)]

theorem rate_upper (hn : 0 < n) (j : ℕ) : rate n j ≤ (n + (j:ℝ))^2 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans (div_le_self (by positivity) h1)
  nlinarith [show 0 ≤ (n:ℝ) * j by positivity]

/-- Reciprocal of the round moment of r^j. -/
def scale (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => scale n j * (2 * (n + (j:ℝ) + 1) / (n + 2 * (j:ℝ) + 1))

@[simp] theorem scale_zero (n : ℕ) : scale n 0 = 1 := rfl

theorem scale_succ (n j : ℕ) :
    scale n (j+1) = scale n j * (2 * (n + (j:ℝ) + 1) / (n + 2 * (j:ℝ) + 1)) := rfl

theorem scale_pos (n j : ℕ) : 0 < scale n j := by
  induction j with
  | zero => simp
  | succ j ih => rw [scale_succ]; positivity

theorem scale_le (n j : ℕ) : scale n j ≤ 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [scale_succ, pow_succ]
    refine mul_le_mul ih ?_ (by positivity) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]

def power (n j : ℕ) (r : ℝ) : ℝ := scale n j * r ^ j

@[simp] theorem power_zero (n : ℕ) (r : ℝ) : power n 0 r = 1 := by simp [power]

theorem power_nonneg (n j : ℕ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ power n j r :=
  mul_nonneg (scale_pos _ _).le (pow_nonneg hr _)

end YauGap.Heat
