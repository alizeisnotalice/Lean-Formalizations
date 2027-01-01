module

public import Gap.Recovery.RecoveryBracketTransport

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ENNReal ContDiff InnerProductSpace TensorProduct

variable {n : ℕ} {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

local instance recoveryClippedFieldJetsMeasurableSpace : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := borel _
local instance recoveryClippedFieldJetsBorelSpace : BorelSpace (Amb n ⊗[ℝ] Amb n) := ⟨rfl⟩

namespace RecoveryGradientList

variable (L : RecoveryGradientList n ι)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem potentialBivector_spatial_smooth (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g : ι → ℝ → Amb n → ℝ) (hg : ∀ i t, ContDiff ℝ ∞ (g i t))
    (q : ℝ → ℝ → ℝ) (i : ι) (t r : ℝ) :
    ContDiff ℝ ∞ (fun x => L.potentialBivector hn g q (i,t,r,x)) := by
  let H : Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
    ((Real.sqrt 2)⁻¹ • (TensorProduct.mkL ℝ (Amb n) (Amb n) -
        (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
      ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
  change ContDiff ℝ ∞ (fun x => (Real.sqrt t/L.s) • H x
    (gradS (recoveryHeatPrimitive hn (fun y => L.ρ y*g i t y) (q t r)) x))
  exact (H.contDiff.clm_apply (contDiff_gradS (recoveryHeatPrimitive_smooth hn (hρ.mul (hg i t)) (q t r)))).const_smul (Real.sqrt t/L.s)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem scaledGradient_spatial_smooth (i : ι) (t r : ℝ) :
    ContDiff ℝ ∞ (fun x => L.scaledGradient (i,t,r,x)) := by
  let H : Amb n →L[ℝ] Amb n →L[ℝ] Amb n ⊗[ℝ] Amb n :=
    ((Real.sqrt 2)⁻¹ • (TensorProduct.mkL ℝ (Amb n) (Amb n) -
        (TensorProduct.mkL ℝ (Amb n) (Amb n)).flip)).comp
      ((Real.sqrt (n : ℝ))⁻¹ • ContinuousLinearMap.id ℝ (Amb n))
  change ContDiff ℝ ∞ (fun x => Real.sqrt t • H x (gradS (L.f i) x))
  exact (H.contDiff.clm_apply (contDiff_gradS (L.f_smooth i))).const_smul (Real.sqrt t)

omit [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] in
theorem clippedField_spatial_smooth (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h : ℝ} (hh : 0 < h) (i : ι) (t r : ℝ) :
    ContDiff ℝ ∞ (fun x => L.clippedField hn g β h (i,t,r,x)) :=
  (hβ i t).smul ((radialDetector_contDiff (Real.rpow_pos_of_pos hh _)).comp
    ((L.scaledGradient_spatial_smooth i t r).sub
      (L.potentialBivector_spatial_smooth hn hρ g hg (fun t _ => t) i t r)))

theorem clippedField_measurable (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i))) (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) {h : ℝ} (hh : 0 < h) :
    Measurable (L.clippedField hn g β h) := by
  have h₁ : Measurable (fun p : Sample n ι => β p.1 p.2.1 p.2.2.2) :=
    measurable_from_prod_countable_right fun i => (hB i).comp (measurable_fst.prodMk measurable_snd.snd)
  have h₂ := L.potentialBivector_measurable hn hG hg hρ (q := fun t _ => t) measurable_fst
  exact h₁.smul ((radialDetector_contDiff (Real.rpow_pos_of_pos hh _)).continuous.measurable.comp
    (L.scaledGradient_measurable.sub h₂))

/-- The actual M.36 cancellation controls the heated M.35 cost, including
its integrability. The same clipped field is used in both heat marginals. -/
theorem clippedField_observeHeat_norm_le (hn : 0 < n) (hρ : ContDiff ℝ ∞ L.ρ)
    (g β : ι → ℝ → Amb n → ℝ)
    (hG : ∀ i, Measurable (Function.uncurry (g i)))
    (hB : ∀ i, Measurable (Function.uncurry (β i)))
    (hg : ∀ i t, ContDiff ℝ ∞ (g i t)) (hβ : ∀ i t, ContDiff ℝ ∞ (β i t))
    {h : ℝ} (hh : 0 < h) (hMass : L.mass ≠ (⊤ : ℝ≥0∞))
    (hBounds : ∀ᵐ p ∂L.observationLaw h 2, 0 ≤ β p.1 p.2.1 p.2.2.2 ∧ β p.1 p.2.1 p.2.2.2 ≤ 1)
    (hZ : MemLp (L.potentialBivector hn g (fun t _ => t)) 2 (L.observationLaw h 2)) :
    let E := observeHeat (fun p => L.clippedField hn g β h p + L.potentialBivector hn g (fun t _ => t) p)
    Integrable (fun p => ‖E p‖) (L.observationLaw h 1) ∧
      (∫ p,‖E p‖ ∂L.observationLaw h 1) ≤ L.clippedCancellation hn g β h := by
  let z := L.potentialBivector hn g (fun t _ => t)
  let Y := L.clippedField hn g β h
  let ν := L.observationLaw h 2
  let _ : IsFiniteMeasure ν := ⟨(L.observationLaw_univ hn hh (by norm_num : (0:ℝ) < 2)).trans_lt (lt_top_iff_ne_top.2 hMass)⟩
  have hY := L.clippedField_measurable hn hρ g β hG hB hg hh
  have hZₘ := L.potentialBivector_measurable hn hG hg hρ (q := fun t _ => t) measurable_fst
  let K := h^(-1/16 : ℝ)
  have hYbd : ∀ᵐ p ∂ν, ‖Y p‖ ≤ 2*K := by
    filter_upwards [hBounds] with p hp
    change ‖β p.1 p.2.1 p.2.2.2 • radialDetector K (L.scaledGradient p-z p)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hp.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans (radialDetector_norm_le (Real.rpow_pos_of_pos hh _) _)
  have hYI := (integrable_const (2*K) (μ := ν)).mono' hY.aestronglyMeasurable hYbd
  exact observationLaw_heat_norm_le hn L hh (hY.add hZₘ) (fun i t r =>
    (L.clippedField_spatial_smooth hn hρ g β hg hβ hh i t r).continuous.add
      (L.potentialBivector_spatial_smooth hn hρ g hg (fun t _ => t) i t r).continuous)
    (hYI.add (hZ.integrable (by norm_num))).norm

end RecoveryGradientList

end YauGap.Recovery
