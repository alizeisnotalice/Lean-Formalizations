module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set

/-- The strict first-doubling growth comparison used to reach λ=49/100
in the common averaging of Proposition 8.3. -/
theorem commonScale_first_doubling :
    (96 : ℝ) / (96 - 49 / 100) <
      ∫ z in (1 : ℝ)..2, 96 * z ^ (-1 - 96 + 1 / 2 - 1 / 400 : ℝ) := by
  let p : ℝ := -1 - 96 + 1 / 2 - 1 / 400
  have hPow : (2 : ℝ) ^ (p + 1) < (1 : ℝ) / 16384 := by
    calc
      _ < (2 : ℝ) ^ (-(14 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num [p])
      _ = _ := by
        rw [show -(14 : ℝ) = -((14 : ℕ) : ℝ) by norm_num, Real.rpow_neg_natCast]
        norm_num
  change (96 : ℝ) / (96 - 49 / 100) < ∫ z in (1 : ℝ)..2, 96 * z ^ p
  rw [intervalIntegral.integral_const_mul, integral_rpow (r := p), Real.one_rpow]
  · have hDiv : ((1 / 16384 : ℝ) - 1) / (p + 1) < ((2 : ℝ) ^ (p + 1) - 1) / (p + 1) := by
      simp only [div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right (sub_lt_sub_right hPow 1)
        (by norm_num [p])
    have hMul := mul_lt_mul_of_pos_left hDiv (show (0 : ℝ) < 96 by norm_num)
    exact (show (96 : ℝ) / (96 - 49 / 100) <
      96 * ((1 / 16384 : ℝ) - 1) / (p + 1) by norm_num [p]).trans (by
        rw [mul_div_assoc]
        exact hMul)
  · right
    refine ⟨by norm_num [p], ?_⟩
    rw [uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num)]
    norm_num

end YauGap.Recovery
