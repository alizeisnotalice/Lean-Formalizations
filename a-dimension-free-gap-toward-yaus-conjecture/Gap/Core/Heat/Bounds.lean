module
public import Gap.Core.Heat.Majorant

/-! # Local uniform bounds at every differential order -/

@[expose] public noncomputable section
open Finset
namespace YauGap.Heat
variable {n j l : ℕ} {R r δ t : ℝ}

theorem powerJet_bound (n b : ℕ) (hl : j ≤ l) (hr : |r| ≤ R) :
    |powerJet n b r j| ≤ base n R l ^ (2*l+b) := by
  let B := base n R l
  have hone : 1 ≤ B := base_one _ _ _
  have hj : (j:ℝ) ≤ l := by exact_mod_cast hl
  have hb : (j:ℝ) ≤ B := by
    unfold B base
    linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) n,abs_nonneg R]
  have hb' : |r| ≤ B := by
    unfold B base
    linarith [Nat.cast_nonneg (α := ℝ) l,Nat.cast_nonneg (α := ℝ) n,le_abs_self R]
  have hs : scale n j ≤ B ^ l :=
    (scale_le n j).trans ((pow_le_pow_left₀ (by norm_num) (base_lower n R l) j).trans
      (pow_le_pow_right₀ hone hl))
  have hd : (j.descFactorial b : ℝ) ≤ B ^ b := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg j) hb b)
    exact_mod_cast Nat.descFactorial_le_pow j b
  have hp : |r| ^ (j-b) ≤ B ^ l :=
    (pow_le_pow_left₀ (abs_nonneg _) hb' _).trans (pow_le_pow_right₀ hone (by omega))
  rw [powerJet, abs_mul, abs_mul, abs_pow, abs_of_pos (scale_pos _ _),
    abs_of_nonneg (Nat.cast_nonneg _), show 2*l+b = l+b+l by omega, pow_add, pow_add]
  exact mul_le_mul (mul_le_mul hs hd (by positivity) (by positivity)) hp
    (by positivity) (by positivity)

theorem zonal_bound (hn : 0 < n) (b l : ℕ) (hr : |r| ≤ R) :
    |zonal n b l r| ≤ base n R l ^ (5*l+b+1) := by
  let B := base n R l
  have hb := base_pos n R l
  calc
    _ ≤ ∑ j ∈ range (l+1), |dual n l j * powerJet n b r j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (l+1), B ^ (5*l+b) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, show 5*l+b = 3*l+(2*l+b) by omega, pow_add]
      refine mul_le_mul ((dual_bound hn l j).trans ?_)
        (powerJet_bound n b (Nat.le_of_lt_succ (mem_range.mp hj)) hr) (abs_nonneg _)
        (pow_nonneg hb.le _)
      apply pow_le_pow_left₀ (by positivity)
      unfold B base
      linarith [abs_nonneg R]
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, pow_succ, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Nat.cast_add, Nat.cast_one, base]
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) l, abs_nonneg R]

theorem term_bound (hn : 0 < n) (a b l : ℕ) (ht : δ ≤ t) (hr : |r| ≤ R) :
    ‖term n a b l t r‖ ≤ majorant n (b+1+2*a) R δ l := by
  have hb := base_pos n R l
  have hrate : rate n l ≤ base n R l ^ 2 := by
    refine (rate_upper hn l).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    unfold base
    linarith [Nat.cast_nonneg (α := ℝ) l,abs_nonneg R]
  have hw : |wave n l t| ≤ wave n l δ := by
    rw [wave,wave,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left ht (neg_nonpos.mpr (rate_nonneg _ _))
  rw [Real.norm_eq_abs,term,mul_right_comm,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (rate_nonneg _ _),majorant,show 5*l+(b+1+2*a) = 2*a+(5*l+b+1) by omega,
    pow_add,pow_mul]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (rate_nonneg _ _) hrate _)
    (zonal_bound hn _ _ hr) (abs_nonneg _) (by positivity)) hw (abs_nonneg _) (by positivity)

theorem summable_term (hn : 0 < n) (a b : ℕ) (ht : 0 < t) (r : ℝ) :
    Summable (fun l => term n a b l t r) :=
  .of_norm_bounded (majorant_summable hn (b+1+2*a) |r| ht)
    (fun l => term_bound hn a b l le_rfl le_rfl)

end YauGap.Heat
