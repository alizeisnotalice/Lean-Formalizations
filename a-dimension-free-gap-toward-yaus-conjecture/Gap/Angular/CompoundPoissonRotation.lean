module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Normed.Operator.Mul

open MeasureTheory NormedSpace
open scoped MeasureTheory

@[expose] public section

namespace YauGap

variable {Γ : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [Monoid Γ] [MeasurableMul₂ Γ]

/-- The probability distribution after a given number of independent steps. -/
noncomputable def measureConvPower (ν : Measure Γ) : ℕ → Measure Γ
  | 0 => Measure.dirac 1
  | k+1 => measureConvPower ν k ∗ₘ ν

instance measureConvPower_probability (ν : Measure Γ) [IsProbabilityMeasure ν] (k : ℕ) :
    IsProbabilityMeasure (measureConvPower ν k) := by
  induction k with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ k hk => exact Measure.probabilitymeasure_of_probabilitymeasures_mconv _ _

/-- The probability distribution of a Poisson number of independent rotation
steps, represented by its positive countable sum. -/
noncomputable def compoundPoissonRotation (ν : Measure Γ) (r : NNReal) : Measure Γ :=
  Measure.sum (fun k ↦ ENNReal.ofReal (Real.exp (-r) * (r : ℝ)^k / k.factorial) •
    measureConvPower ν k)

instance compoundPoissonRotation_probability (ν : Measure Γ) [IsProbabilityMeasure ν] (r : NNReal) :
    IsProbabilityMeasure (compoundPoissonRotation ν r) := by
  constructor
  unfold compoundPoissonRotation
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  have h := ProbabilityTheory.hasSum_one_poissonMeasure r
  exact ((ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) h.summable).symm.trans
    (congrArg ENNReal.ofReal h.tsum_eq)).trans ENNReal.ofReal_one

variable [TopologicalSpace Γ] [CompactSpace Γ] [BorelSpace Γ]

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

private theorem integrable_of_continuous_on_compact {μ : Measure Γ} [IsFiniteMeasure μ]
    {map : Γ → E} (hm : Continuous map) : Integrable map μ := by
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set Γ)).bddAbove_image hm.norm.continuousOn
  exact Integrable.of_bound hm.aestronglyMeasurable_of_compactSpace M
    (Filter.Eventually.of_forall fun g ↦ hM ⟨g, Set.mem_univ _, rfl⟩)

/-- Multiplicativity of moments under convolution for actual continuous
finite-dimensional representations. -/
theorem integral_mconv_representation
    (m : Γ →* E) (hm : Continuous m) (μ ν : Measure Γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∫ g, m g ∂(μ ∗ₘ ν)) = (∫ g, m g ∂μ) * (∫ g, m g ∂ν) := by
  unfold Measure.mconv
  rw [integral_map measurable_mul.aemeasurable hm.aestronglyMeasurable_of_compactSpace]
  simp_rw [map_mul]
  exact integral_prod_bilin (ContinuousLinearMap.mul ℝ E)
    (integrable_of_continuous_on_compact hm) (integrable_of_continuous_on_compact hm)

theorem integral_measureConvPower_representation
    (m : Γ →* E) (hm : Continuous m) (ν : Measure Γ) [IsProbabilityMeasure ν] (k : ℕ) :
    (∫ g, m g ∂measureConvPower ν k) = (∫ g, m g ∂ν)^k := by
  induction k with
  | zero => simp [measureConvPower]
  | succ k hk =>
      rw [measureConvPower, integral_mconv_representation m hm, hk, pow_succ]

/-- Poissonization makes every matrix moment an exact exponential before
taking a small-angle limit, eliminating a product-formula approximation. -/
theorem integral_compoundPoissonRotation_representation
    (m : Γ →* E) (hm : Continuous m) (ν : Measure Γ) [IsProbabilityMeasure ν] (r : NNReal) :
    (∫ g, m g ∂compoundPoissonRotation ν r) =
      exp ((r : ℝ) • ((∫ g, m g ∂ν) - 1)) := by
  let avg := ∫ g, m g ∂ν
  have hi := integrable_of_continuous_on_compact (μ := compoundPoissonRotation ν r) hm
  unfold compoundPoissonRotation at hi ⊢
  rw [integral_sum_measure hi]
  simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : 0 ≤
     Real.exp (-(r : ℝ)) * (r : ℝ)^_ / (Nat.factorial (_))), integral_measureConvPower_representation m hm]
  have hsum := (exp_series_hasSum_exp' (𝕂 := ℝ) ((r : ℝ) • avg)).const_smul (Real.exp (-(r : ℝ)))
  have hform (k : ℕ) :
      (Real.exp (-(r : ℝ)) * (r : ℝ)^k / k.factorial) • avg ^ k =
        Real.exp (-(r : ℝ)) • ((k.factorial : ℝ)⁻¹) • (((r : ℝ) • avg)^k) := by
    simp only [smul_pow, smul_smul]
    congr 1
    ring
  let +nondep : NormedAlgebra ℚ E := .restrictScalars ℚ ℝ E
  have hfactor : Real.exp (-(r : ℝ)) • exp ((r : ℝ) • avg) =
      exp ((r : ℝ) • (avg - 1)) := by
    rw [smul_sub, sub_eq_neg_add, exp_add_of_commute]
    · rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm,
        ← Real.exp_eq_exp_ℝ, Algebra.smul_def]
    · exact ((Commute.one_left ((r : ℝ) • avg)).smul_left (r : ℝ)).neg_left
  change (∑' k, (Real.exp (-(r : ℝ)) * (r : ℝ)^k / k.factorial) • avg ^ k) = _
  simp_rw [hform]
  exact hsum.tsum_eq.trans hfactor

end YauGap
