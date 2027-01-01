module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public noncomputable section

namespace YauGap.Selection

theorem gaussian_padded_band {c K j : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K) :
    Real.exp (-c*(max 0 (|j|-K))^2) ≤
      Real.exp (c*K^2)*Real.exp (-(c/2)*j^2) := by
  let d := max 0 (|j|-K)
  have hd : 0 ≤ d := le_max_left _ _
  have hJK : |j| ≤ d+K := by
    have h := le_max_right (0:ℝ) (|j|-K)
    linarith only [h]
  have h := pow_le_pow_left₀ (abs_nonneg j) hJK 2
  rw [sq_abs] at h
  have hj : j^2 ≤ 2*d^2+2*K^2 := by nlinarith only [h,sq_nonneg (d-K)]
  have hE : -c*d^2 ≤ c*K^2+(-(c/2)*j^2) := by nlinarith only [mul_le_mul_of_nonneg_left hj hc]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hE

theorem summable_integer_gaussian {c : ℝ} (hc : 0 < c) :
    Summable (fun j : ℤ => Real.exp (-c*(j:ℝ)^2)) := by
  have hNat : Summable (fun j : ℕ => Real.exp (-c*(j:ℝ)^2)) := by
    apply Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
      (Real.summable_exp_nat_mul_iff.2 (show -c < 0 by linarith only [hc]))
    intro j
    apply Real.exp_le_exp.mpr
    have h : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast (Nat.le_pow (a := j) (by decide : 0 < 2))
    exact (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hc.le)).trans_eq (mul_comm _ _)
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_natCast,Int.cast_neg,neg_pow,show (-1:ℝ)^2 = 1 by norm_num,one_mul] using hNat

end YauGap.Selection
