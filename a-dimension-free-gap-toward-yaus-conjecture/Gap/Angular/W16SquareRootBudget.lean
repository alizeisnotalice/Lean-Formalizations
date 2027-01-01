module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace YauGap.Geometry

/-- Normalize the two W16 source factors under their actual time budgets. -/
theorem w16_square_root_budget {k a e w i C₀ C₁ C₂ : ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (he : e ≤ C₀*k) (hw : w ≤ C₁*k) (hi : i ≤ C₂*a) :
    Real.sqrt (e+w)*Real.sqrt (e+i) ≤
      (1+C₀+C₁+C₂)*Real.sqrt k*Real.sqrt (k+a) := by
  let C := 1+C₀+C₁+C₂
  have hC : 0 ≤ C := by unfold C; positivity
  have hL : e+w ≤ C*k := by
    have h₁ := mul_le_mul_of_nonneg_right (show C₀+C₁ ≤ C by unfold C; linarith) hk
    linarith only [he,hw,h₁]
  have hR : e+i ≤ C*(k+a) := by
    have h₁ := mul_le_mul_of_nonneg_right (show C₀ ≤ C by unfold C; linarith) hk
    have h₂ := mul_le_mul_of_nonneg_right (show C₂ ≤ C by unfold C; linarith) ha
    linarith only [he,hi,h₁,h₂]
  calc
    _ ≤ Real.sqrt (C*k)*Real.sqrt (C*(k+a)) :=
      mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt hR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hC,Real.sqrt_mul hC]
      calc
        _ = (Real.sqrt C)^2*Real.sqrt k*Real.sqrt (k+a) := by ring
        _ = _ := by rw [Real.sq_sqrt hC]

end YauGap.Geometry
