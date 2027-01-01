module

public import Gap.Core.Round
public import Gap.Recovery.PositiveTrace
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace ContDiff Topology

/-- Tangential derivative of the test in the positive trace argument,
on the actual radius-sqrt(n) sphere projection. -/
theorem gradS_traceTest {n : ℕ} (u Y : Amb n → ℝ) (ε : ℝ) (x : Amb n)
    (hu : DifferentiableAt ℝ u x) (hY : DifferentiableAt ℝ Y x)
    (hε : u x + ε ≠ 0) :
    gradS (fun y => Y y ^ 2 / (u y + ε)) x =
      (2 * (Y x / (u x + ε))) • gradS Y x -
      (Y x / (u x + ε)) ^ 2 • gradS u x := by
  have hShift := hu.hasFDerivAt.add (hasFDerivAt_const ε x)
  simp only [add_zero] at hShift
  have hi := (hasDerivAt_inv hε).comp_hasFDerivAt x hShift
  have hSquare := hY.hasFDerivAt.mul hY.hasFDerivAt
  have hProduct := hSquare.mul hi
  have hGrad : HasGradientAt (fun y => Y y ^ 2 / (u y + ε))
      ((2 * (Y x / (u x + ε))) • gradient Y x -
        (Y x / (u x + ε)) ^ 2 • gradient u x) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert hProduct using 1
    · funext y
      rw [pow_two, div_eq_mul_inv]
      rfl
    · ext z
      simp
      field_simp
      ring
  unfold gradS
  rw [hGrad.gradient, map_sub, map_smul, map_smul]

/-- The global smooth reciprocal, equal to the intended test multiplier on
the nonnegative range. Its transition lies strictly between the pole and 0. -/
def traceReciprocal (ε v : ℝ) : ℝ :=
  Real.smoothTransition ((v + 3 * ε / 4) / (ε / 2)) * (v + ε)⁻¹

theorem traceReciprocal_eq {ε v : ℝ} (hε : 0 < ε) (hv : -(ε / 4) ≤ v) :
    traceReciprocal ε v = (v + ε)⁻¹ := by
  have hc : 1 ≤ (v + 3 * ε / 4) / (ε / 2) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  simp [traceReciprocal, Real.smoothTransition.one_of_one_le hc]

theorem traceReciprocal_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (traceReciprocal ε) := by
  apply contDiff_iff_contDiffAt.2
  intro v
  by_cases hp : v + ε = 0
  · apply (contDiff_const.contDiffAt : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℝ)) v).congr_of_eventuallyEq
    have hStrict : v < -(3 * ε / 4) := by linarith
    filter_upwards [continuousAt_id.eventually_lt continuousAt_const hStrict] with y hy
    change y < -(3 * ε / 4) at hy
    rw [traceReciprocal, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith : y + 3 * ε / 4 ≤ 0) (by positivity)), zero_mul]
  have hc : ContDiff ℝ ∞ (fun y : ℝ => Real.smoothTransition ((y + 3 * ε / 4) / (ε / 2))) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)
  exact hc.contDiffAt.mul ((contDiff_id.add contDiff_const).contDiffAt.inv hp)

def roundTraceTest {n : ℕ} (u Y : Amb n → ℝ) (ε : ℝ) (x : Amb n) : ℝ :=
  Y x ^ 2 * traceReciprocal ε (u x)

theorem roundTraceTest_contDiff {n : ℕ} {u Y : Amb n → ℝ} {ε : ℝ}
    (hu : ContDiff ℝ ∞ u) (hY : ContDiff ℝ ∞ Y) (hε : 0 < ε) :
    ContDiff ℝ ∞ (roundTraceTest u Y ε) :=
  (hY.pow 2).mul ((traceReciprocal_contDiff hε).comp hu)

theorem gradS_roundTraceTest {n : ℕ} (u Y : Amb n → ℝ) (ε : ℝ) (x : Amb n)
    (hu : DifferentiableAt ℝ u x) (hY : DifferentiableAt ℝ Y x)
    (huPos : 0 ≤ u x) (hε : 0 < ε) :
    gradS (roundTraceTest u Y ε) x =
      (2 * (Y x / (u x + ε))) • gradS Y x -
      (Y x / (u x + ε)) ^ 2 • gradS u x := by
  have heq : roundTraceTest u Y ε =ᶠ[nhds x] fun y => Y y ^ 2 / (u y + ε) := by
    have hlt : -(ε / 4) < u x := by linarith
    filter_upwards [continuousAt_const.eventually_lt hu.continuousAt hlt] with y hy
    simp [roundTraceTest, traceReciprocal_eq hε (le_of_lt hy), div_eq_mul_inv]
  unfold gradS
  rw [heq.gradient_eq]
  exact gradS_traceTest u Y ε x hu hY (by positivity)

end YauGap.Recovery
