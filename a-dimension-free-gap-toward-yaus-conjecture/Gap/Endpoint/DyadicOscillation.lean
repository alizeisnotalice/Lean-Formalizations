module

public import Gap.Endpoint.LimitOrder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter
open scoped ENNReal Topology

/-- The scale used on successive heat annuli in (P:28). -/
def dyadicHeatFraction (h : ℝ) (j : ℕ) : ℝ := h / 2 ^ j

theorem dyadicHeatFraction_rpow {h : ℝ} (hh : 0 ≤ h) (exponent : ℝ) (j : ℕ) :
    (dyadicHeatFraction h j) ^ exponent = h ^ exponent * ((1 / 2 : ℝ) ^ exponent) ^ j := by
  have hq : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp : ((1 / 2 : ℝ) ^ j) ^ exponent = ((1 / 2 : ℝ) ^ exponent) ^ j := by
    calc
      ((1 / 2 : ℝ) ^ j) ^ exponent = (1 / 2 : ℝ) ^ ((j : ℝ) * exponent) := by
        rw [Real.rpow_mul hq, Real.rpow_natCast]
      _ = (1 / 2 : ℝ) ^ (exponent * (j : ℝ)) := by rw [mul_comm (j : ℝ) exponent]
      _ = ((1 / 2 : ℝ) ^ exponent) ^ j := by rw [Real.rpow_mul hq, Real.rpow_natCast]
  rw [dyadicHeatFraction, div_eq_mul_inv, ← inv_pow, ← one_div, Real.mul_rpow hh (pow_nonneg hq _), hp]

/-- In the paper's heat fractions, the ratio of the leading annular terms
depends only on the fixed exponent. The frequency-dependent remainder
constants are eliminated after the two inner upper limits, at fixed
frequency. -/
theorem fixed_frequency_dyadic_assembly
    (pairing : ℝ → ℕ → ℝ → ℕ → ℝ)
    {C exponent h : ℝ} (hC : 0 ≤ C) (hExponent : 0 < exponent) (hh : 0 < h)
    (hAnnulus : ∀ k j,
      iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0)
        (fun δ input => ENNReal.ofReal |pairing k j δ input - pairing k (j + 1) δ input|) ≤
        ENNReal.ofReal (C * (dyadicHeatFraction h j) ^ exponent))
    (hRemainder : ∀ k, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ j,
      iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0)
        (fun δ input => ENNReal.ofReal |pairing k j δ input|) ≤
        ENNReal.ofReal (Ck * (dyadicHeatFraction h j) ^ exponent)) :
    ∀ k, iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0)
        (fun δ input => ENNReal.ofReal |pairing k 0 δ input|) ≤
      ENNReal.ofReal ((C / (1 - ((1 / 2 : ℝ) ^ exponent))) * h ^ exponent) := by
  intro k
  obtain ⟨Ck, hCk, hrem⟩ := hRemainder k
  let q := (1 / 2 : ℝ) ^ exponent
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hqLt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hExponent
  have hqLt' : ENNReal.ofReal q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 hqLt
  have hcoef (D : ℝ) (hD : 0 ≤ D) (j : ℕ) :
      ENNReal.ofReal (D * (dyadicHeatFraction h j) ^ exponent) =
        ENNReal.ofReal (D * h ^ exponent) * (ENNReal.ofReal q) ^ j := by
    rw [dyadicHeatFraction_rpow hh.le, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hh.le _)),
      ENNReal.ofReal_pow hq]
  have hA (j : ℕ) :
      iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0)
        (fun δ input => ENNReal.ofReal |pairing k j δ input - pairing k (j + 1) δ input|) ≤
        ENNReal.ofReal (C * h ^ exponent) * (ENNReal.ofReal q) ^ j :=
    (hAnnulus k j).trans_eq (hcoef C hC j)
  have hB (j : ℕ) :
      iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0)
        (fun δ input => ENNReal.ofReal |pairing k j δ input|) ≤
        ENNReal.ofReal (Ck * h ^ exponent) * (ENNReal.ofReal q) ^ j :=
    (hrem j).trans_eq (hcoef Ck hCk j)
  have hbound := telescope_dyadic_iteratedUpper (𝓝[Set.Ioi (0 : ℝ)] 0) (pairing k)
    hqLt' ENNReal.ofReal_ne_top hA hB
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hqLt),
    ← ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg hh.le _))] at hbound
  convert hbound using 1
  congr 1
  dsimp [q]
  rw [div_eq_mul_inv]
  ring

end YauGap.Endpoint
