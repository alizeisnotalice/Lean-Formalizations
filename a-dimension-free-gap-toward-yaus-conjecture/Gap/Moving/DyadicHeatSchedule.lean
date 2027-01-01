module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace YauGap.Moving

/-- The remaining heat time after successive bisections. -/
def dyadicHeatTime (s : ℝ) (k : ℕ) : ℝ := s/(2 : ℝ)^k

/-- Retain half the original level separation as the remaining time tends to zero. -/
def dyadicLevelBuffer (B : ℝ) (k : ℕ) : ℝ := B/2+(B/2)*(7/8 : ℝ)^k

theorem dyadicHeatTime_positive {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < dyadicHeatTime s k := div_pos hs (by positivity)

theorem dyadicHeatTime_split (s : ℝ) (k : ℕ) :
    dyadicHeatTime s k = dyadicHeatTime s (k+1)+dyadicHeatTime s (k+1) := by
  simp only [dyadicHeatTime,pow_succ]
  ring

theorem dyadicLevelBuffer_diff (B : ℝ) (k : ℕ) :
    dyadicLevelBuffer B k-dyadicLevelBuffer B (k+1) = B/16*(7/8 : ℝ)^k := by
  simp only [dyadicLevelBuffer,pow_succ]
  ring

theorem dyadicLevelBuffer_drift {B D s t : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (hst : s ≤ t)
    (hB : 16*D ≤ B) (k : ℕ) :
    2*(D/t)*dyadicHeatTime s (k+1) ≤ dyadicLevelBuffer B k-dyadicLevelBuffer B (k+1) := by
  have ht := hs.trans_le hst
  rw [dyadicLevelBuffer_diff,dyadicHeatTime,pow_succ]
  have he : 2*(D/t)*(s/(2^k*2)) = D*(s/t)*(1/2 : ℝ)^k := by
    rw [div_pow,one_pow]
    field_simp [ht.ne']
  rw [he]
  have ha : D*(s/t) ≤ B/16 := by
    have hh := mul_le_of_le_one_right hD ((div_le_one ht).mpr hst)
    linarith only [hh,hB]
  exact mul_le_mul ha (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by linarith only [hB,hD])

theorem dyadicLevelBuffer_exponent {B D s t : ℝ} (hD : 0 < D) (hs : 0 < s) (k : ℕ) :
    (dyadicLevelBuffer B k-dyadicLevelBuffer B (k+1))^2*t / (16*D*dyadicHeatTime s (k+1)) =
      (B^2*t/(2048*D*s))*(49/32 : ℝ)^k := by
  rw [dyadicLevelBuffer_diff,dyadicHeatTime,pow_succ,mul_pow,← pow_mul]
  have he : (7/8 : ℝ)^(k*2)*(2 : ℝ)^k = (49/32 : ℝ)^k := by
    rw [mul_comm k 2,pow_mul,← mul_pow]
    congr 1
    norm_num
  rw [← he]
  field_simp [hD.ne',hs.ne']
  <;> ring

/-- The exact positive-time dyadic prefactors are dominated by a geometric
series as soon as the displacement exponent has an absolute reserve. -/
theorem dyadic_gaussian_sum {r : ℝ} (hr : 8 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, (2 : ℝ)^(k+1)*(2*Real.exp (-(r*(49/32 : ℝ)^k)))) ≤ 8*Real.exp (-r) := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 8).trans hr
  have hp (k : ℕ) : (2 : ℝ)^(k+1)*(2*Real.exp (-(r*(49/32 : ℝ)^k))) ≤
      (4*Real.exp (-r))*(1/2 : ℝ)^k := by
    have hb : 1+(k:ℝ)*(17/32) ≤ (49/32 : ℝ)^k := by
      simpa only [show (1 : ℝ)+17/32 = 49/32 by norm_num] using
        (one_add_mul_le_pow (show (-2 : ℝ) ≤ 17/32 by norm_num) k)
    have hmul := mul_le_mul_of_nonneg_left hb hr₀
    have hc : 4 ≤ r*(17/32) := by linarith only [hr]
    have hk := mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℝ) by positivity)
    have hd : -(r*(49/32 : ℝ)^k) ≤ -r+(-4)*(k:ℝ) := by nlinarith only [hmul,hk]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hd) (show 0 ≤ (2 : ℝ) by norm_num)) (by positivity)).trans
    rw [Real.exp_add,mul_comm (-4 : ℝ) (k:ℝ),Real.exp_natCast_mul,pow_succ]
    have hExp : Real.exp (-4) ≤ 1/4 := by
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1/4)]
      have hh := Real.add_one_le_exp (4 : ℝ)
      norm_num
      linarith only [hh]
    have hg := pow_le_pow_left₀ (Real.exp_nonneg _) hExp k
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ (2 : ℝ)^k*2 by positivity)).trans_eq ?_
    rw [show (2 : ℝ)^k * 2 * (2 * (Real.exp (-r) * (1/4 : ℝ)^k)) =
      (4*Real.exp (-r)) * ((2 : ℝ)^k*(1/4 : ℝ)^k) by ring,← mul_pow]
    congr 2
    norm_num
  have hG (N : ℕ) : (∑ k ∈ Finset.range N, (1/2 : ℝ)^k) = 2*(1-(1/2 : ℝ)^N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range N, (4*Real.exp (-r))*(1/2 : ℝ)^k := Finset.sum_le_sum fun k _ => hp k
    _ = 4*Real.exp (-r)*(2*(1-(1/2 : ℝ)^N)) := by rw [← Finset.mul_sum,hG]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) (show 0 ≤ (1/2 : ℝ)^N by positivity))
        (show 0 ≤ 8*Real.exp (-r) by positivity)
      linarith only [h]

end YauGap.Moving
