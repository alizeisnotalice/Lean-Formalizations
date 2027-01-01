module

public import Gap.Moving.RoundInverse
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter
open scoped Topology

/-- Laplace-to-resolvent identification on a Banach graph. The improper
integral is taken in the graph domain, so applying the generator to the
integral is justified by boundedness on that domain. -/
theorem heatLaplace_graph_resolvent
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (J A : E →L[ℝ] H) (a : ℝ) (u : ℝ → E)
    (hContinuous : ContinuousWithinAt (fun t => J (u t)) (Ici 0) 0)
    (hDerivative : ∀ t > 0, HasDerivAt (fun r => J (u r)) (-A (u t)) t)
    (hIntegrable : IntegrableOn (fun t => Real.exp (-a * t) • u t) (Ioi 0))
    (hAtTop : Tendsto (fun t => Real.exp (-a * t) • J (u t)) atTop (𝓝 0)) :
    (a • J + A) (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • u t) = J (u 0) := by
  let T := a • J + A
  let v := fun t => Real.exp (-a * t) • J (u t)
  let w := fun t => Real.exp (-a * t) • u t
  have hDeriv (t : ℝ) (ht : 0 < t) : HasDerivAt v (-T (w t)) t := by
    have hExp : HasDerivAt (fun r : ℝ => Real.exp (-a * r))
        (Real.exp (-a * t) * (-a)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-a)).exp
    apply (hExp.smul (hDerivative t ht)).congr_deriv
    change _ = -(a • J (Real.exp (-a * t) • u t) + A (Real.exp (-a * t) • u t))
    simp only [map_smul, smul_neg]
    module
  have hCont : ContinuousWithinAt v (Ici 0) 0 :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).smul
      hContinuous
  have hTI : IntegrableOn (fun t => T (w t)) (Ioi 0) := T.integrable_comp hIntegrable
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hCont
    (fun t ht => hDeriv t ht) hTI.neg hAtTop
  rw [integral_neg, T.integral_comp_comm hIntegrable] at hFTC
  simp only [v, mul_zero, Real.exp_zero, one_smul, zero_sub, neg_inj] at hFTC
  exact hFTC

/-- The same identification for the actual shifted round Laplacian on the
physical Sobolev graph. This uses the genuine graph load, with uniqueness
available from its separately proved injectivity. -/
theorem round_heatLaplace_eq_shiftedLoad {n : ℕ} (a : ℝ)
    (u : ℝ → Moving.RoundDomain n)
    (hContinuous : ContinuousWithinAt (fun t => Moving.roundH2Value (u t)) (Ici 0) 0)
    (hDerivative : ∀ t > 0,
      HasDerivAt (fun r => Moving.roundH2Value (u r)) (-(Moving.roundH2D n (u t))) t)
    (hIntegrable : IntegrableOn (fun t => Real.exp (-a * t) • u t) (Ioi 0))
    (hAtTop : Tendsto (fun t => Real.exp (-a * t) • Moving.roundH2Value (u t)) atTop (𝓝 0)) :
    Moving.shiftedRoundLoad a 1 (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • u t) =
      Moving.roundH2Value (u 0) := by
  simpa only [Moving.shiftedRoundLoad, one_smul] using
    heatLaplace_graph_resolvent Moving.roundH2Value (Moving.roundH2D n) a u
      hContinuous hDerivative hIntegrable hAtTop

/-- Exponential damping is Bochner integrable for any bounded measurable
heat orbit, in either the value or graph norm. -/
theorem damped_heatOrbit_integrable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 0 < a) (u : ℝ → H) (C : ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ t > 0, ‖u t‖ ≤ C) :
    IntegrableOn (fun t => Real.exp (-a * t) • u t) (Ioi 0) := by
  have he := (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr ha) (0 : ℝ)).mul_const C
  apply he.mono' ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul hMeas)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change ‖Real.exp (-a * t) • u t‖ ≤ Real.exp (-a * t) * C
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hBound t ht) (Real.exp_nonneg _)

theorem damped_heatOrbit_tendsto_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 0 < a) (u : ℝ → H) (C : ℝ) (hBound : ∀ t > 0, ‖u t‖ ≤ C) :
    Tendsto (fun t => Real.exp (-a * t) • u t) atTop (𝓝 0) := by
  have hExp : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_iff_pos.mpr ha)).2 tendsto_id)
  have hExpC : Tendsto (fun t : ℝ => Real.exp (-a * t) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hExp.mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hExpC
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hBound t ht) (Real.exp_nonneg _)

/-- Laplace–Poisson integration against a single weak test. A bounded
value-space heat orbit suffices, without derivative bounds on the datum
or on the heat path as t decreases to zero. -/
theorem heatLaplace_weakTest
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (J A : H →L[ℝ] ℝ) {a : ℝ} (ha : 0 < a) (u : ℝ → H) (C : ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (Ioi (0 : ℝ))))
    (hBound : ∀ t > 0, ‖u t‖ ≤ C)
    (hContinuous : ContinuousWithinAt u (Ici 0) 0)
    (hDerivative : ∀ t > 0, HasDerivAt (fun r => J (u r)) (-A (u t)) t) :
    (a • J + A) (∫ t in Ioi (0 : ℝ), Real.exp (-a * t) • u t) = J (u 0) := by
  apply heatLaplace_graph_resolvent J A a u
    (J.continuous.continuousAt.comp_continuousWithinAt hContinuous)
    hDerivative (damped_heatOrbit_integrable ha u C hMeas hBound)
  exact damped_heatOrbit_tendsto_zero ha (fun t => J (u t)) (‖J‖ * C)
    (fun t ht => (J.le_opNorm (u t)).trans (mul_le_mul_of_nonneg_left (hBound t ht) (norm_nonneg _)))

end YauGap.Recovery
