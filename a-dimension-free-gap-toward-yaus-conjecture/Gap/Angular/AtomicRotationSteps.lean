module

public import Gap.Angular.CompoundPoissonRotation

open MeasureTheory Filter
open scoped ENNReal NNReal

@[expose] public section

namespace YauGap

variable {Γ ι : Type*} [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [Fintype ι] [Nonempty ι]

/-- The equally weighted law of a finite family of atoms. Repeated atoms
retain their corresponding repeated labels. -/
noncomputable def finiteAtomicLaw (step : ι → Γ) : Measure Γ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • (∑ i, Measure.dirac (step i))

instance finiteAtomicLaw_probability (step : ι → Γ) :
    IsProbabilityMeasure (finiteAtomicLaw step) := by
  constructor
  unfold finiteAtomicLaw
  change (Fintype.card ι : ℝ≥0∞)⁻¹ * ((∑ i, Measure.dirac (step i)) Set.univ) = 1
  rw [_root_.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_one]
  exact ENNReal.inv_mul_cancel (by positivity : (Fintype.card ι : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)

theorem integral_finiteAtomicLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (step : ι → Γ) (f : Γ → E) :
    (∫ g, f g ∂finiteAtomicLaw step) = (Fintype.card ι : ℝ)⁻¹ • ∑ i, f (step i) := by
  unfold finiteAtomicLaw
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by finiteness))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- One step chooses a coordinate plane and one of the two angle signs
independently. The angle parameter is a real number, not a discretized label. -/
noncomputable def symmetricAtomicStep (step : ι → ℝ → Γ) (h : ℝ) : Measure Γ :=
  (1 / 2 : ℝ≥0∞) • finiteAtomicLaw (fun i ↦ step i h) +
    (1 / 2 : ℝ≥0∞) • finiteAtomicLaw (fun i ↦ step i (-h))

instance symmetricAtomicStep_probability (step : ι → ℝ → Γ) (h : ℝ) :
    IsProbabilityMeasure (symmetricAtomicStep step h) := by
  constructor
  unfold symmetricAtomicStep
  change ((1/2 : ℝ≥0∞) * finiteAtomicLaw (fun i ↦ step i h) Set.univ +
    (1/2 : ℝ≥0∞) * finiteAtomicLaw (fun i ↦ step i (-h)) Set.univ) = 1
  simp only [measure_univ, mul_one]
  exact ENNReal.add_halves 1

section Expectation

variable [TopologicalSpace Γ] [CompactSpace Γ] [BorelSpace Γ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_symmetricAtomicStep (step : ι → ℝ → Γ) (h : ℝ) (m : Γ → E)
    (hm : Continuous m) :
    (∫ g, m g ∂symmetricAtomicStep step h) =
      (1 / (2 * (Fintype.card ι : ℝ))) • ∑ i, (m (step i h) + m (step i (-h))) := by
  have hi (t : ℝ) : Integrable m (finiteAtomicLaw (fun i ↦ step i t)) :=
    hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold symmetricAtomicStep
  rw [integral_add_measure ((hi h).smul_measure (by norm_num))
    ((hi (-h)).smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure,
    integral_finiteAtomicLaw, integral_finiteAtomicLaw, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, smul_smul, smul_smul, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  ring

end Expectation

end YauGap
