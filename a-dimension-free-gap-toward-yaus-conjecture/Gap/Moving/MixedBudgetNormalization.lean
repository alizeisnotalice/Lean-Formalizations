module
public import Gap.Moving.ActualFirstMixedLog

@[expose] public noncomputable section
open scoped ENNReal

namespace YauGap.Moving

/-- The two absolute mixed errors both have the physical factor
`sqrt (s*K) * sqrt (E+s*K)`, before choosing the dimension. -/
theorem actual_mixed_budget_normalization {s K E D G L C : ℝ} (hs : 0 < s) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hG : 0 ≤ G) (hL : 0 ≤ L) (hC : 0 ≤ C)
    {U V : ℝ≥0∞} (hU : U ≤ ENNReal.ofReal E) (hV : V ≤ ENNReal.ofReal (D*s^2*K)) :
    let α := Real.sqrt G*Real.sqrt (2*C+2*D)
    let β := Real.sqrt (L*D)
    let R := Real.sqrt (s*K)*Real.sqrt (s*K+E)
    (ENNReal.ofReal (G*K))^(1/2:ℝ)*(ENNReal.ofReal (2*C*s)*U+2*V)^(1/2:ℝ) ≤
      ENNReal.ofReal (α*R) ∧
    (ENNReal.ofReal (L/s)*U)^(1/2:ℝ)*V^(1/2:ℝ) ≤ ENNReal.ofReal (β*R) := by
  let α := Real.sqrt G*Real.sqrt (2*C+2*D)
  let β := Real.sqrt (L*D)
  let R := Real.sqrt (s*K)*Real.sqrt (s*K+E)
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have hC' : 0 ≤ 2*C+2*D := by positivity
  have hRV : 0 ≤ D*s^2*K := by positivity
  have hMul : 0 ≤ 2*C*s := by positivity
  have hK' : 0 ≤ s*K := by positivity
  have hK'' : 0 ≤ s*K+E := by positivity
  have hW : ENNReal.ofReal (2*C*s)*U+2*V ≤ ENNReal.ofReal ((2*C+2*D)*s*(s*K+E)) := by
    calc
      _ ≤ ENNReal.ofReal (2*C*s)*ENNReal.ofReal E+2*ENNReal.ofReal (D*s^2*K) :=
        add_le_add (mul_le_mul_right hU _) (mul_le_mul_right hV _)
      _ = ENNReal.ofReal (2*C*s*E+2*(D*s^2*K)) := by
        rw [← ENNReal.ofReal_mul hMul,← (show ENNReal.ofReal (2:ℝ) = 2 by norm_num),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
          ← ENNReal.ofReal_add (mul_nonneg hMul hE) (mul_nonneg (by norm_num) hRV)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h₁ := mul_nonneg hC (mul_nonneg (sq_nonneg s) hK)
        have h₂ := mul_nonneg hD (mul_nonneg hs.le hE)
        nlinarith only [h₁,h₂])
  have hL' : 0 ≤ L/s := div_nonneg hL hs.le
  have hSq (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x^(1/2:ℝ) = ENNReal.ofReal (Real.sqrt x) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hx hp,Real.sqrt_eq_rpow]
  constructor
  · refine (mul_le_mul_right (ENNReal.rpow_le_rpow hW hp) _).trans ?_
    rw [hSq _ (mul_nonneg hG hK),hSq _ (by positivity),← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.sqrt_mul hG,Real.sqrt_mul (mul_nonneg hC' hs.le),Real.sqrt_mul hC',Real.sqrt_mul hs.le]
    exact le_of_eq (by ring)
  · have hU' : ENNReal.ofReal (L/s)*U ≤ ENNReal.ofReal (L/s*(s*K+E)) := by
      rw [ENNReal.ofReal_mul hL']
      exact mul_le_mul_right (hU.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hK'))) _
    refine (mul_le_mul (ENNReal.rpow_le_rpow hU' hp) (ENNReal.rpow_le_rpow hV hp) zero_le zero_le).trans ?_
    rw [hSq _ (mul_nonneg hL' hK''),hSq _ hRV,← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : (L/s*(s*K+E))*(D*s^2*K) = (L*D)*(s*K)*(s*K+E) := by
      field_simp [hs.ne']
    rw [← Real.sqrt_mul (mul_nonneg hL' hK''),hEq,
      Real.sqrt_mul (mul_nonneg (mul_nonneg hL hD) hK'),Real.sqrt_mul (mul_nonneg hL hD)]
    exact le_of_eq (by ring)

end YauGap.Moving
