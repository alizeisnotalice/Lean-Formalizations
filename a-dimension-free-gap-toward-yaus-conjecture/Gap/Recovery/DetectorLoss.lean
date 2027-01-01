module

public import Gap.Recovery.DetectorRotation
public import Gap.Recovery.DetectedMass

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- The full detector is exactly one at a supported observation with
both cutoff and gradient in their identity regimes. -/
def detectorGood (a : ℝ) (Y : Amb n → Amb n) (ψ : Amb n → ℝ) :
    Set (Amb n × TensorRotationGroup n) :=
  {p | ‖p.1‖ = Real.sqrt (n : ℝ) ∧
    ψ ((Unitary.linearIsometryEquiv p.2).symm p.1) = 1 ∧
    ‖Y ((Unitary.linearIsometryEquiv p.2).symm p.1)‖ ≤ a}

theorem measurableSet_detectorGood (a : ℝ) {Y : Amb n → Amb n} (hY : Measurable Y)
    {ψ : Amb n → ℝ} (hψ : Measurable ψ) : MeasurableSet (detectorGood a Y ψ) := by
  have hInv : Continuous (fun p : Amb n × TensorRotationGroup n =>
      (Unitary.linearIsometryEquiv p.2).symm p.1) := by
    have hC : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (hC.comp continuous_snd).clm_apply continuous_fst
  exact (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
    ((measurableSet_eq_fun (hψ.comp hInv.measurable) measurable_const).inter
     (measurableSet_le (hY.comp hInv.measurable).norm measurable_const))

/-- The positive mass conclusion of the detector on the genuine
round rotation pair law. Its loss is exactly the mass outside the
cutoff/gradient identity region, plus the original error measure. -/
theorem actual_detector_positive_mass (hn : 0 < n) (t : NNReal) {a : ℝ} (ha : 0 < a)
    {A : Amb n → End n}
    (hA : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Admissible y (A y))
    {Y : Amb n → Amb n} (hY : Measurable Y) {ψ : Amb n → ℝ} (hψ : Measurable ψ)
    (hψBounds : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (μ pos ε : Measure (Amb n)) [SFinite μ] [SFinite pos] [SFinite ε]
    {c : ℝ≥0∞} (hDom : c • μ ≤ pos + ε) :
    let ν := tensorHeatLaw n hn t
    let good := detectorGood a Y ψ
    c * μ Set.univ ≤
      (∫⁻ p : Amb n × TensorRotationGroup n,
        ENNReal.ofReal (transportedDetector a Y ψ A p.2 p.1) ∂pos.prod ν) +
        c * (μ.prod ν) goodᶜ + ε Set.univ := by
  let ν := tensorHeatLaw n hn t
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let good := detectorGood a Y ψ
  let D : Amb n × TensorRotationGroup n → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (transportedDetector a Y ψ A p.2 p.1)
  have hp : c • (μ.prod ν) ≤ pos.prod ν + ε.prod ν := by
    rw [← Measure.prod_smul_left, ← Measure.add_prod]
    exact Measure.prod_mono hDom le_rfl
  have hGood : MeasurableSet good := measurableSet_detectorGood a hY hψ
  have hOn (p : Amb n × TensorRotationGroup n) (hp : p ∈ good) : D p = 1 := by
    have h := transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hA hψBounds p.2 hp.1
    change ENNReal.ofReal (transportedDetector a Y ψ A p.2 p.1) = 1
    rw [h.2.2 hp.2.2,hp.2.1,ENNReal.ofReal_one]
  have hMass (m : Measure (Amb n)) : (m.prod ν) Set.univ = m Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod,measure_univ (μ := ν),mul_one]
  simpa only [hMass] using
    detectedMass_of_domination (μ.prod ν) (pos.prod ν) (ε.prod ν) c good hGood D hOn hp

/-- Under the same transport the negative part costs at most its original
mass, since the transported complementary tensor has trace one. -/
theorem actual_detector_negative_mass (hn : 0 < n) (t : NNReal) {a : ℝ} (ha : 0 < a)
    {A : Amb n → End n}
    (hA : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Admissible y (A y))
    {Y : Amb n → Amb n} {ψ : Amb n → ℝ}
    (hψBounds : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (neg : Measure (Amb n)) [SFinite neg] (hNeg : ∀ᵐ y ∂neg, ‖y‖ = Real.sqrt (n : ℝ)) :
    (∫⁻ p : Amb n × TensorRotationGroup n,
      ENNReal.ofReal (transportedDetector a Y ψ A p.2 p.1) ∂neg.prod (tensorHeatLaw n hn t))
      ≤ neg Set.univ := by
  let ν := tensorHeatLaw n hn t
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let S := {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)}
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hNeg' : ∀ᵐ p : Amb n × TensorRotationGroup n ∂neg.prod ν, p ∈ S ×ˢ Set.univ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod MeasurableSet.univ)).2
      (hNeg.mono fun y hy => Eventually.of_forall fun g =>
        show (y,g) ∈ S ×ˢ Set.univ from ⟨hy,trivial⟩)
  have hTest : ∀ᵐ p : Amb n × TensorRotationGroup n ∂neg.prod ν,
      ENNReal.ofReal (transportedDetector a Y ψ A p.2 p.1) ≤ 1 :=
    hNeg'.mono fun p hp => by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hA hψBounds p.2 hp.1).2.1
  calc
    _ ≤ ∫⁻ _ : Amb n × TensorRotationGroup n, (1 : ℝ≥0∞) ∂neg.prod ν := lintegral_mono_ae hTest
    _ = _ := by rw [lintegral_const,one_mul,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ := ν),mul_one]

end YauGap.Recovery
