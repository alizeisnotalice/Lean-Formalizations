module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter NormedSpace
open scoped Topology

@[expose] public section

namespace YauGap

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

/-- The symmetric second difference of the Banach-algebra exponential.
The limit follows from two first derivatives and the inverse identity for
the two exponentials. -/
theorem centered_exp_tendsto (D : E) :
    Tendsto (fun h : ℝ ↦ (h^2)⁻¹ • (exp (h • D) + exp (-h • D) - 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (D^2)) := by
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have hp : Tendsto (fun h : ℝ ↦ h⁻¹ • (exp (h • D) - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 D) := by
    have hd : HasDerivAt (fun h : ℝ ↦ exp (h • D)) D 0 := by
      simpa only [zero_smul, exp_zero, one_mul, mul_one] using (hasDerivAt_exp_smul_const D (0 : ℝ))
    simpa only [zero_add, zero_smul, exp_zero] using hd.tendsto_slope_zero
  have hn : Tendsto (fun h : ℝ ↦ h⁻¹ • (exp (-h • D) - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (-D)) := by
    simpa only [smul_neg, neg_smul] using (show
      Tendsto (fun h : ℝ ↦ h⁻¹ • (exp (h • (-D)) - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 (-D)) from by
        have hd : HasDerivAt (fun h : ℝ ↦ exp (h • (-D))) (-D) 0 := by
          simpa only [zero_smul, exp_zero, one_mul, mul_one] using (hasDerivAt_exp_smul_const (-D) (0 : ℝ))
        simpa only [zero_add, zero_smul, exp_zero] using hd.tendsto_slope_zero)
  have hlim := hp.mul hn |>.neg
  simp only [mul_neg, neg_neg, ← pow_two] at hlim
  refine hlim.congr' (Eventually.of_forall fun h ↦ ?_)
  have hInv : exp (h • D) * exp (-h • D) = 1 := by
    rw [neg_smul, ← exp_add_of_commute (Commute.refl (h • D)).neg_right, add_neg_cancel, exp_zero]
  change -(h⁻¹ • (exp (h • D) - 1) * h⁻¹ • (exp (-h • D) - 1)) =
    (h^2)⁻¹ • (exp (h • D) + exp (-h • D) - 2)
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two, ← inv_pow, ← smul_neg]
  congr 1
  rw [sub_mul, mul_sub, hInv, mul_one, one_mul, ← one_add_one_eq_two]
  abel

end YauGap
