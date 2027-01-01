module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity

@[expose] public noncomputable section

namespace YauGap.Recovery

/-- Algebra for the final annulus estimate. The score term uses one
square root of the small positive-primitive parameter. -/
theorem annulus_small_parameter {s l d C A B E K M γ : ℝ}
    (hs : 0 < s) (hl : 0 < l) (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hM : M ≤ A*s*l*B) :
    (C*d*s/l)*M+Real.sqrt ((K*s)*M*(γ*(d*s^2*E/l))) ≤
      s^2*Real.sqrt d*(C*A+Real.sqrt (K*A*γ))*(B+E) := by
  have hdRoot : d ≤ Real.sqrt d := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hd,pow_two]
    exact mul_le_of_le_one_right hd hd₁
  have hFirst : (C*d*s/l)*M ≤ s^2*Real.sqrt d*(C*A)*(B+E) := by
    calc
      _ ≤ (C*d*s/l)*(A*s*l*B) := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = (C*A*s^2*B)*d := by field_simp
      _ ≤ (C*A*s^2*B)*Real.sqrt d := mul_le_mul_of_nonneg_left hdRoot (by positivity)
      _ = (s^2*Real.sqrt d*(C*A))*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) (by positivity)
  have hSquareRootProduct : Real.sqrt (B*E) ≤ B+E := by
    apply le_of_sq_le_sq _ (add_nonneg hB hE)
    rw [Real.sq_sqrt (mul_nonneg hB hE)]
    nlinarith only [mul_nonneg hB hE,sq_nonneg B,sq_nonneg E]
  have hSecond : Real.sqrt ((K*s)*M*(γ*(d*s^2*E/l))) ≤
      s^2*Real.sqrt d*Real.sqrt (K*A*γ)*(B+E) := by
    calc
      _ ≤ Real.sqrt ((K*s)*(A*s*l*B)*(γ*(d*s^2*E/l))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity))
      _ = s^2*Real.sqrt d*Real.sqrt (K*A*γ)*Real.sqrt (B*E) := by
        rw [show (K*s)*(A*s*l*B)*(γ*(d*s^2*E/l)) = (s^2)^2*(d*((K*A*γ)*(B*E))) by
          field_simp]
        rw [Real.sqrt_mul (sq_nonneg (s^2)),Real.sqrt_sq (sq_nonneg s),
          Real.sqrt_mul hd,Real.sqrt_mul (by positivity)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hSquareRootProduct (by positivity)
  exact (add_le_add hFirst hSecond).trans_eq (by ring)

end YauGap.Recovery
