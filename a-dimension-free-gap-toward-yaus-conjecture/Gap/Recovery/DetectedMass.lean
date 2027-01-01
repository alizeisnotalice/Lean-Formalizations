module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- The positive charge detector on an arbitrary heat-displacement law.
The support loss and the signed approximation loss enter as genuine
measures, retaining the mass error uniformly when summed over a list. -/
theorem detectedMass_of_domination {M : Type*} [MeasurableSpace M]
    (μ pos ε : Measure M) (c : ℝ≥0∞) (good : Set M) (hGood : MeasurableSet good)
    (D : M → ℝ≥0∞) (hOn : ∀ x ∈ good, D x = 1) (hDom : c • μ ≤ pos + ε) :
    c * μ univ ≤ (∫⁻ x, D x ∂pos) + c * μ goodᶜ + ε univ := by
  have hTrace : pos good ≤ ∫⁻ x, D x ∂pos := by
    rw [← lintegral_indicator_one hGood]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ good
    · simp [indicator_of_mem hx, hOn x hx]
    · simp [indicator_of_notMem hx]
  have hgoodMass : c * μ good ≤ pos good + ε good := by
    have h := hDom good
    simpa only [smul_apply, add_apply, smul_eq_mul] using h
  have hMass : μ univ = μ good + μ goodᶜ := by
    rw [← measure_union disjoint_compl_right hGood.compl, union_compl_self]
  calc
    _ = c * μ good + c * μ goodᶜ := by rw [hMass, mul_add]
    _ ≤ (pos good + ε good) + c * μ goodᶜ := add_le_add hgoodMass le_rfl
    _ ≤ ((∫⁻ x, D x ∂pos) + ε univ) + c * μ goodᶜ :=
      add_le_add (add_le_add hTrace (measure_mono (subset_univ good))) le_rfl
    _ = _ := by ac_rfl

/-- On the negative charge the same detector costs at most its mass. -/
theorem detectedMass_negative_bound {M : Type*} [MeasurableSpace M]
    (neg : Measure M) (D : M → ℝ≥0∞) (hD : ∀ x, D x ≤ 1) :
    (∫⁻ x, D x ∂neg) ≤ neg univ := by
  calc
    _ ≤ ∫⁻ _ : M, (1 : ℝ≥0∞) ∂neg := lintegral_mono hD
    _ = _ := by simp

/-- Propagation of charge dominance through the common Markov kernel and
its resulting detected-mass inequality. In particular the original mass
and the approximation mass are unchanged by propagation. -/
theorem detectedMass_after_markov
    {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    (K : Kernel M N) [IsMarkovKernel K] (μ pos ε : Measure M) (c : ℝ≥0∞)
    (good : Set N) (hGood : MeasurableSet good) (D : N → ℝ≥0∞)
    (hOn : ∀ x ∈ good, D x = 1) (hDom : c • μ ≤ pos + ε) :
    c * μ univ ≤ (∫⁻ x, D x ∂(K ∘ₘ pos)) + c * (K ∘ₘ μ) goodᶜ + ε univ := by
  have hdomK : c • (K ∘ₘ μ) ≤ (K ∘ₘ pos) + (K ∘ₘ ε) := by
    rw [← Measure.comp_smul, ← Measure.comp_add]
    apply Measure.le_iff.2
    intro s hs
    rw [Measure.bind_apply hs K.aemeasurable, Measure.bind_apply hs K.aemeasurable]
    exact lintegral_mono' hDom le_rfl
  simpa only [Measure.comp_apply_univ] using
    detectedMass_of_domination (K ∘ₘ μ) (K ∘ₘ pos) (K ∘ₘ ε) c good hGood D hOn hdomK

end YauGap.Recovery
