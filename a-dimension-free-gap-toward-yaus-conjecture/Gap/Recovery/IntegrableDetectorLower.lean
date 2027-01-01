module

public import Gap.Recovery.BorelDetectorLower
public import Gap.Recovery.IntegrableDetectorPairing

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Selection
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

/-- The lower bound for the signed transported tensor trace. The discarded
mass is the actual scalar heat probability of missing the detector. -/
theorem actual_round_detector_lower_integrable (hn : 0 < n) {t a c : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hc : 0 ≤ c) {A : Amb n → End n} {ρ g : Amb n → ℝ} (h : SmoothPair ρ A)
    (hg : Measurable g) (hG : Integrable (fun x => ρ x*g x) (round n))
    {Y : Amb n → Amb n} (hY : Measurable Y)
    {ψ : Amb n → ℝ} (hψ : Measurable ψ)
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
  have hgPos : Measurable gPos := hg.max measurable_const
  have hgNeg : Measurable gNeg := hg.neg.max measurable_const
  have hgInt : Integrable g τ := weighted_integrable_of_mul_round_integrable h hg hG
  have hgPosInt : Integrable gPos τ := hgInt.norm.mono' hgPos.aestronglyMeasurable (ae_of_all _ fun x => by
    change ‖max (g x) 0‖ ≤ ‖g x‖
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _))
  have hgNegInt : Integrable gNeg τ := hgInt.norm.mono' hgNeg.aestronglyMeasurable (ae_of_all _ fun x => by
    change ‖max (-g x) 0‖ ≤ ‖g x‖
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le (neg_le_abs _) (abs_nonneg _))
  let _ : IsFiniteMeasure pos := isFiniteMeasure_withDensity_ofReal hgPosInt.2
  let _ : IsFiniteMeasure neg := isFiniteMeasure_withDensity_ofReal hgNegInt.2
  have hPos : ∀ᵐ y ∂pos, ‖y‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hNeg : ∀ᵐ y ∂neg, ‖y‖ = Real.sqrt (n : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le h.2.2.1.2.1
  have hAdm (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : Admissible y (A y) :=
    (h.2.2.2 y hy).2.1
  have hPosMass := actual_detector_positive_mass hn (Real.toNNReal t) ha hAdm
    hY hψ hψBounds μ pos ε hDom
  change ENNReal.ofReal c * μ Set.univ ≤ U + ENNReal.ofReal c * B + ε Set.univ at hPosMass
  have hNegMass := actual_detector_negative_mass hn (Real.toNNReal t) ha (Y := Y)
    hAdm hψBounds neg hNeg
  have hU : U = ENNReal.ofReal (∫ y, w y ∂pos) :=
    integral_transportedDetector_borel_eq hn _ ha h.2.1.continuous hAdm hY hψ hψBounds pos hPos
  have hUNeg : (∫⁻ p, ENNReal.ofReal (W p) ∂neg.prod ν) =
      ENNReal.ofReal (∫ y, w y ∂neg) :=
    integral_transportedDetector_borel_eq hn _ ha h.2.1.continuous hAdm hY hψ hψBounds neg hNeg
  have hW : Measurable W := measurable_transportedDetector ha hY hψ h.2.1.continuous
  have hw : Measurable w := hW.stronglyMeasurable.integral_prod_right'.measurable
  have hwBounds (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : 0 ≤ w y ∧ w y ≤ 1 := by
    have hPoint (j : TensorRotationGroup n) : 0 ≤ W (y,j) ∧ W (y,j) ≤ 1 :=
      let he := transportedDetector_bounds hn ha (Y := Y) (ψ := ψ) hAdm hψBounds j hy
      ⟨he.1,he.2.1⟩
    have hCy : Measurable (fun j => W (y,j)) :=
      hW.comp (measurable_const.prodMk measurable_id)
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
    rw [integral_withDensity_eq_integral_toReal_smul hgNeg.ennreal_ofReal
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
    rw [integral_withDensity_eq_integral_toReal_smul hgPos.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hgNeg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hp (y : Amb n) : (ENNReal.ofReal (gPos y)).toReal • w y = gPos y*w y := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ gPos y from le_max_right _ _),smul_eq_mul]
    have hn (y : Amb n) : (ENNReal.ofReal (gNeg y)).toReal • w y = gNeg y*w y := by
      rw [ENNReal.toReal_ofReal (show 0 ≤ gNeg y from le_max_right _ _),smul_eq_mul]
    simp_rw [hp,hn]
  have hp := round_transported_detector_pairing_integrable hn ht ha hY hψ h.1.continuous hg h.2.1.continuous
    hAdm hψBounds hG
  change _ = ∫ y, (ρ y*g y)*w y ∂round n at hp
  rw [show (fun y => (ρ y*g y)*w y) = (fun y => ρ y*(g y*w y)) from
    funext fun _ => mul_assoc _ _ _,← weighted_integral_eq_mul h] at hp
  rw [hSplit] at hp
  have hBad := detector_bad_mass_eq_scalar_heat hn ht μ hμ (a := a) hY hψ
  change B = _ at hBad
  dsimp only
  rw [← hBad]
  change c*μ.real Set.univ ≤ _ at hPosReal
  change _ ≤ _ + c*B.toReal + ε.real Set.univ + ∫ y, gNeg y ∂τ
  linarith only [hPosReal,hNegReal,hp]

end YauGap.Recovery
