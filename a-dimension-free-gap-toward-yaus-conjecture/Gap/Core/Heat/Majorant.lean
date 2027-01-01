module
public import Gap.Core.Heat.Zonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Summable Gaussian majorants uniform on positive-time compact sets -/

@[expose] public noncomputable section
open Filter Finset
open scoped Topology
namespace YauGap.Heat
variable {n l : ℕ} {R δ r t : ℝ}

def base (n : ℕ) (R : ℝ) (l : ℕ) := 2 * (l:ℝ) + (n + 2 + |R|)

theorem base_lower (n : ℕ) (R : ℝ) (l : ℕ) : 2 ≤ base n R l := by
  rw [base]
  linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) n, abs_nonneg R]

theorem base_one (n : ℕ) (R : ℝ) (l : ℕ) : 1 ≤ base n R l :=
  (by norm_num : (1:ℝ) ≤ 2).trans (base_lower _ _ _)

theorem base_pos (n : ℕ) (R : ℝ) (l : ℕ) : 0 < base n R l :=
  zero_lt_one.trans_le (base_one _ _ _)

theorem base_log (n : ℕ) (R : ℝ) :
    Tendsto (fun l : ℕ => Real.log (base n R l) / l) atTop (𝓝 0) := by
  have h : Tendsto (base n R) atTop atTop := by
    refine tendsto_atTop_mono (f := fun l : ℕ => (l:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro l
    rw [base]
    linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) n, abs_nonneg R]
  have ht := (Real.tendsto_pow_log_div_mul_add_atTop ((1:ℝ)/2)
    (-((n:ℝ)+2+|R|)/2) 1 (by norm_num)).comp h
  have he (l : ℕ) : (1:ℝ)/2 * base n R l + (-((n:ℝ)+2+|R|)/2) = l := by unfold base; ring
  simpa only [Function.comp_def,he,pow_one] using ht

def majorant (n k : ℕ) (R δ : ℝ) (l : ℕ) :=
  base n R l ^ (5*l+k) * wave n l δ

theorem majorant_summable (hn : 0 < n) (k : ℕ) (R : ℝ) (hd : 0 < δ) :
    Summable (majorant n k R δ) := by
  have hlim : Tendsto (fun l : ℕ => (5 + (k:ℝ)/l) * (Real.log (base n R l) / l) + 1 / (l:ℝ))
      atTop (𝓝 0) := by
    have hc (c : ℝ) := (tendsto_const_nhds (x := c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, add_zero] using (((hc k).const_add 5).mul (base_log n R)).add (hc 1)
  apply Summable.of_norm_bounded_eventually Real.summable_exp_neg_nat
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0,
    hlim.eventually (gt_mem_nhds (div_pos hd (by positivity : (0:ℝ) < n)))] with l hl he
  have hb := base_pos n R l
  have hl' : (0:ℝ) < l := by positivity
  have hex : ((5*l+k : ℕ):ℝ) * Real.log (base n R l) + l ≤ (l:ℝ)^2 / n * δ := by
    have hh := mul_le_mul_of_nonneg_right he.le (sq_nonneg (l:ℝ))
    push_cast
    convert hh using 1 <;> field_simp
  have hq := mul_le_mul_of_nonneg_right (rate_quadratic hn l) hd.le
  rw [majorant, wave, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← Real.exp_log (pow_pos hb _), Real.log_pow, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hex,hq]

end YauGap.Heat
