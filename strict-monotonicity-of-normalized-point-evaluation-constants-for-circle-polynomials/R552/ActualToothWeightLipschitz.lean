module
public import R552.ActualToothODE
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_polynomial_eval_contDiff_real (P : Polynomial ℂ) : ContDiff ℝ 1 (fun z : ℂ => P.eval z) := by
  rw [show (fun z : ℂ => P.eval z)=(fun z : ℂ => ∑ j∈P.support,P.coeff j*z^j) by funext z; rw [Polynomial.eval_eq_sum]; rfl]
  apply ContDiff.sum
  intro j hj
  exact contDiff_const.mul (contDiff_id.pow _)

theorem actual_toothWeight_lipschitz {n : ℕ} (p : StrictExponent) :
    ∃ L : NNReal, LipschitzOnWith L (toothWeight n p) (Metric.closedBall 0 1) := by
  have hP := actual_polynomial_eval_contDiff_real (extremalPolynomial n p)
  have hp : ContDiff ℝ 1 (fun z : ℂ => ‖(extremalPolynomial n p).eval z‖^(p:ℝ)) :=
    (contDiff_norm_rpow p.2).comp hP
  have hf : ContDiff ℝ 1 (toothWeight n p) := by
    unfold toothWeight normalizedExtremalWeight
    exact (contDiff_const.sub Complex.reCLM.contDiff).mul (hp.div_const _)
  exact hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 1) (ProperSpace.isCompact_closedBall 0 1)

end R552
