module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # A positive L² kernel inequality without a finiteness convention at zero -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace YauGap.Schur
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {R C : ℝ≥0∞} {K : X → Y → ℝ≥0∞}

theorem half_sq (a : ℝ≥0∞) : (a^(1/(2:ℝ)))^2 = a := by
  simpa using ENNReal.rpow_inv_natCast_pow (n := 2) (by norm_num) a

theorem integrated_square (μ : Measure X) {a b : X → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) :
    (∫⁻ x, a x*b x ∂μ)^2 ≤ (∫⁻ x, a x ∂μ)*(∫⁻ x, a x*(b x)^2 ∂μ) := by
  let c (x : X) := a x ^ (1/(2:ℝ))
  have hc : Measurable c := ha.pow_const _
  have hp : (c*(c*b)) = (fun x => a x*b x) := by
    funext x
    rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,← sq]
    exact congrArg (· * b x) (half_sq _)
  have hi := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hc.aemeasurable (hc.mul hb).aemeasurable
  rw [hp] at hi
  apply (pow_le_pow_left₀ (bot_le : (0:ℝ≥0∞) ≤ _) hi 2).trans_eq
  rw [mul_pow,half_sq,half_sq]
  simp only [ENNReal.rpow_two,Pi.mul_apply,mul_pow,c,half_sq]

end YauGap.Schur
