module

public import Gap.Recovery.DetectorBadHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

theorem continuous_transportedDetector {a : ℝ} (ha : 0 < a)
    {Y : Amb n → Amb n} (hY : Continuous Y) {ψ : Amb n → ℝ}
    (hψ : Continuous ψ) {A : Amb n → End n} (hA : Continuous A) :
    Continuous (fun p : Amb n × TensorRotationGroup n => transportedDetector a Y ψ A p.2 p.1) := by
  let x := fun p : Amb n × TensorRotationGroup n => (Unitary.linearIsometryEquiv p.2).symm p.1
  have hx : Continuous x := by
    have hC : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (hC.comp continuous_snd).clm_apply continuous_fst
  have hD := ((radialDetector_contDiff ha).continuous_fderiv (by simp)).comp (hY.comp hx)
  have hT := (continuous_rotateTensor_joint (continuous_complement hA)).comp
    (continuous_snd.prodMk hx)
  simp only [transportedDetector, ← Hodge.traceCLM_apply]
  exact (hψ.comp hx).mul ((Hodge.traceCLM n).continuous.comp (hD.clm_comp hT))

theorem integral_transportedDetector_eq (hn : 0 < n) (t : NNReal) {a : ℝ} (ha : 0 < a)
    {A : Amb n → End n} (hA : Continuous A)
    (hAdm : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → Admissible y (A y))
    {Y : Amb n → Amb n} (hY : Continuous Y) {ψ : Amb n → ℝ} (hψ : Continuous ψ)
    (hψBounds : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) :
    let ν := tensorHeatLaw n hn t
    let W := fun p : Amb n × TensorRotationGroup n => transportedDetector a Y ψ A p.2 p.1
    (∫⁻ p, ENNReal.ofReal (W p) ∂μ.prod ν) = ENNReal.ofReal (∫ y, ∫ j, W (y,j) ∂ν ∂μ) := by
  let ν := tensorHeatLaw n hn t
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let W := fun p : Amb n × TensorRotationGroup n => transportedDetector a Y ψ A p.2 p.1
  have hW : Continuous W := continuous_transportedDetector ha hY hψ hA
  let S := {x : Amb n | ‖x‖ = Real.sqrt (n : ℝ)}
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hOn : ∀ᵐ p : Amb n × TensorRotationGroup n ∂μ.prod ν, p ∈ S ×ˢ Set.univ :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.prod MeasurableSet.univ)).2
      (hμ.mono fun y hy => Eventually.of_forall fun j => ⟨hy,trivial⟩)
  have hBounds : ∀ᵐ p ∂μ.prod ν, 0 ≤ W p ∧ W p ≤ 1 :=
    hOn.mono fun p hp =>
      let h := transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hAdm hψBounds p.2 hp.1
      ⟨h.1,h.2.1⟩
  have hInt : Integrable W (μ.prod ν) :=
    Integrable.of_bound hW.aestronglyMeasurable 1
      (hBounds.mono fun p hp => by rw [Real.norm_eq_abs,abs_of_nonneg hp.1]; exact hp.2)
  change (∫⁻ p, ENNReal.ofReal (W p) ∂μ.prod ν) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (hBounds.mono fun _ hp => hp.1),
    integral_prod _ hInt]

/-- The lower bound for the signed transported tensor trace. The discarded
mass is the actual scalar heat probability of missing the detector. -/
theorem actual_round_detector_lower (hn : 0 < n) {t a c : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hc : 0 ≤ c) {A : Amb n → End n} {ρ g : Amb n → ℝ} (h : SmoothPair ρ A)
    (hg : Continuous g) {Y : Amb n → Amb n} (hY : Continuous Y)
    {ψ : Amb n → ℝ} (hψ : Continuous ψ)
    (hψBounds : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ ψ x ∧ ψ x ≤ 1)
    (μ ε : Measure (Amb n)) [IsFiniteMeasure μ] [IsFiniteMeasure ε]
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ))
    (hDom : ENNReal.ofReal c • μ ≤
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (max (g y) 0)) + ε) :
    let S := tensorRotationHeat hn (Real.toNNReal t) (normalChargeTensor ρ A g)
    let bad := {x : Amb n | ψ x ≠ 1 ∨ a < ‖Y x‖}
    c * μ.real Set.univ ≤
      (∫ x, ψ x * LinearMap.trace ℝ (Amb n)
        ((fderiv ℝ (radialDetector a) (Y x)).comp (S x)).toLinearMap ∂round n) +
        c * (∫⁻ y, ∫⁻ x in bad, ENNReal.ofReal (kernel n t y x) ∂round n ∂μ).toReal +
        ε.real Set.univ + ∫ y, max (-g y) 0 ∂weighted ρ := by
  let τ := weighted ρ
  let ν := tensorHeatLaw n hn (Real.toNNReal t)
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn _
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let gPos := fun y => max (g y) 0
  let gNeg := fun y => max (-g y) 0
  let pos := τ.withDensity (fun y => ENNReal.ofReal (gPos y))
  let neg := τ.withDensity (fun y => ENNReal.ofReal (gNeg y))
  let W := fun p : Amb n × TensorRotationGroup n => transportedDetector a Y ψ A p.2 p.1
  let w := fun y => ∫ j, W (y,j) ∂ν
  let Q := detectorGood a Y ψ
  let B : ℝ≥0∞ := (μ.prod ν) Qᶜ
  let U : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (W p) ∂pos.prod ν
  have hgPos : Continuous gPos := hg.max continuous_const
  have hgNeg : Continuous gNeg := hg.neg.max continuous_const
  have hgPosInt := h.2.2.1.integrable hgPos
  have hgNegInt := h.2.2.1.integrable hgNeg
  let _ : IsFiniteMeasure pos := isFiniteMeasure_withDensity_ofReal hgPosInt.2
  let _ : IsFiniteMeasure neg := isFiniteMeasure_withDensity_ofReal hgNegInt.2
  have hPos : ∀ᵐ y ∂pos, ‖y‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hNeg : ∀ᵐ y ∂neg, ‖y‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hAdm (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : Admissible y (A y) :=
    (h.2.2.2 y hy).2.1
  have hPosMass := actual_detector_positive_mass hn (Real.toNNReal t) ha hAdm
    hY.measurable hψ.measurable hψBounds μ pos ε hDom
  change ENNReal.ofReal c * μ Set.univ ≤ U + ENNReal.ofReal c * B + ε Set.univ at hPosMass
  have hNegMass := actual_detector_negative_mass hn (Real.toNNReal t) ha (Y := Y)
    hAdm hψBounds neg hNeg
  have hU : U = ENNReal.ofReal (∫ y, w y ∂pos) :=
    integral_transportedDetector_eq hn _ ha h.2.1.continuous hAdm hY hψ hψBounds pos hPos
  have hUNeg : (∫⁻ p, ENNReal.ofReal (W p) ∂neg.prod ν) =
      ENNReal.ofReal (∫ y, w y ∂neg) :=
    integral_transportedDetector_eq hn _ ha h.2.1.continuous hAdm hY hψ hψBounds neg hNeg
  have hW : Continuous W := continuous_transportedDetector ha hY hψ h.2.1.continuous
  have hw : Measurable w := hW.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hwBounds (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : 0 ≤ w y ∧ w y ≤ 1 := by
    have hPoint (j : TensorRotationGroup n) : 0 ≤ W (y,j) ∧ W (y,j) ≤ 1 :=
      let he := transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hAdm hψBounds j hy
      ⟨he.1,he.2.1⟩
    have hCy : Continuous (fun j => W (y,j)) :=
      hW.comp ((continuous_const (y := y)).prodMk continuous_id)
    have hi : Integrable (fun j => W (y,j)) ν := Integrable.of_bound hCy.aestronglyMeasurable 1
      (Eventually.of_forall fun j => by rw [Real.norm_eq_abs,abs_of_nonneg (hPoint j).1]; exact (hPoint j).2)
    refine ⟨integral_nonneg fun j => (hPoint j).1,?_⟩
    exact (integral_mono hi (integrable_const 1) fun j => (hPoint j).2).trans_eq (by simp)
  have hwP : 0 ≤ ∫ y, w y ∂pos := integral_nonneg_of_ae (hPos.mono fun y hy => (hwBounds y hy).1)
  have hwN : 0 ≤ ∫ y, w y ∂neg := integral_nonneg_of_ae (hNeg.mono fun y hy => (hwBounds y hy).1)
  have hUFin : U ≠ ⊤ := hU ▸ ENNReal.ofReal_ne_top
  have hBFin : ENNReal.ofReal c * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hSumFin : U + ENNReal.ofReal c * B ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hUFin,hBFin⟩
  have hPosReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hSumFin,measure_ne_top _ _⟩) hPosMass
  rw [ENNReal.toReal_add hSumFin (measure_ne_top _ _), ENNReal.toReal_add hUFin hBFin,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,
    hU,ENNReal.toReal_ofReal hwP] at hPosReal
  change _ ≤ (∫ y, w y ∂pos) + c*B.toReal + ε.real Set.univ at hPosReal
  have hNegReal := ENNReal.toReal_mono (measure_ne_top neg Set.univ) hNegMass
  change (∫⁻ p, ENNReal.ofReal (W p) ∂neg.prod ν).toReal ≤ _ at hNegReal
  rw [hUNeg,ENNReal.toReal_ofReal hwN] at hNegReal
  have hNegUniv : (neg Set.univ).toReal = ∫ y, gNeg y ∂τ := by
    rw [show (neg Set.univ).toReal = ∫ _ : Amb n, (1 : ℝ) ∂neg by
      rw [integral_const,smul_eq_mul,mul_one]; rfl]
    unfold neg
    rw [integral_withDensity_eq_integral_toReal_smul hgNeg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change (ENNReal.ofReal (gNeg y)).toReal • (1 : ℝ) = gNeg y
      rw [ENNReal.toReal_ofReal (show 0 ≤ gNeg y from le_max_right _ _),smul_eq_mul,mul_one]
  rw [hNegUniv] at hNegReal
  have hSplit : (∫ y, g y*w y ∂τ) = (∫ y, w y ∂pos) - ∫ y, w y ∂neg := by
    have hi {f : Amb n → ℝ} (hf : Integrable f τ) :
        Integrable (fun y => f y*w y) τ := by
      apply hf.mono (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      filter_upwards [h.2.2.1.2.1] with y hy
      change ‖f y*w y‖ ≤ ‖f y‖
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by
        rw [Real.norm_eq_abs,abs_of_nonneg (hwBounds y hy).1]
        exact (hwBounds y hy).2)
    have he (y : Amb n) : g y*w y = gPos y*w y - gNeg y*w y := by
      have hp : g y = gPos y - gNeg y := by
        dsimp [gPos,gNeg]
        by_cases h : 0 ≤ g y
        · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
        · have h' := le_of_not_ge h
          simp [max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
      rw [← sub_mul,← hp]
    simp_rw [he]
    rw [integral_sub (hi hgPosInt) (hi hgNegInt)]
    unfold pos neg
    rw [integral_withDensity_eq_integral_toReal_smul hgPos.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hgNeg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hp (y : Amb n) : (ENNReal.ofReal (gPos y)).toReal • w y = gPos y*w y := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ gPos y from le_max_right _ _),smul_eq_mul]
    have hn (y : Amb n) : (ENNReal.ofReal (gNeg y)).toReal • w y = gNeg y*w y := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ gNeg y from le_max_right _ _),smul_eq_mul]
    simp_rw [hp,hn]
  have hp := round_transported_detector_pairing hn (Real.toNNReal t) ha hY hψ h.1.continuous hg h.2.1.continuous
  change _ = ∫ y, (ρ y*g y)*w y ∂round n at hp
  rw [show (fun y => (ρ y*g y)*w y) = (fun y => ρ y*(g y*w y)) from
    funext fun _ => mul_assoc _ _ _,← weighted_integral_eq_mul h] at hp
  rw [hSplit] at hp
  have hBad := detector_bad_mass_eq_scalar_heat hn ht μ hμ (a := a) hY.measurable hψ.measurable
  change B = _ at hBad
  dsimp only
  rw [← hBad]
  change c*μ.real Set.univ ≤ _ at hPosReal
  change _ ≤ _ + c*B.toReal + ε.real Set.univ + ∫ y, gNeg y ∂τ
  linarith only [hPosReal,hNegReal,hp]

end YauGap.Recovery
