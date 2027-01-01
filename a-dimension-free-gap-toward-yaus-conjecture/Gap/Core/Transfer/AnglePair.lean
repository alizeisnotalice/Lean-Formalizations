module
public import Gap.Core.Transfer.AngleRow

/-! # Identification of the mixed angular integral for two bounded Borel weights -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Metric InnerProductSpace

theorem rotation_pair (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {W F : Amb n → ℝ} (hW : Measurable W) (hF : Measurable F) {M : ℝ}
    (hFb : Bounded M F)
    (hWb : ∀ x, ‖x‖ = Real.sqrt n → |W x| ≤ M) :
    let w := ρ * W
    (∫ x, ∫ g : RoundRotationGroup n, (ρ*F) x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (complement A x),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law t ∂round n) =
      RoundNormal.angularI n hn ρ A t (F ∘ radial n) (W ∘ radial n) := by
  let S := sphere (0 : Amb n) 1
  let G := RoundRotationGroup n
  let omegaS := Rotation.sphericalProbability (Amb n)
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let w := ρ * W
  let J : Amb n × G → ℝ := fun (x,g) => (ρ*F) x * w ((g : End n) x) *
    (1 - ⟪Geometry.tensorCoordinates (complement A x),
      Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
  have hB : Continuous (complement A) := continuous_proj.sub h.2.1.continuous
  have hRot : Continuous (fun p : Amb n × G => (p.2 : End n) p.1) :=
    (continuous_subtypeVal.comp continuous_snd).clm_apply continuous_fst
  have hTC : Continuous (Geometry.tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional _
  have hEnd : Continuous (fun p : Amb n × G => (p.2 : End n)) :=
    continuous_subtypeVal.comp continuous_snd
  have hRotB : Continuous (fun p : Amb n × G => rotateTensor p.2 (complement A) p.1) :=
    (((ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hEnd).mul
      (hB.comp hRot)).mul hEnd
  let angle : Amb n × G → ℝ := fun (x,g) => 1 -
    ⟪Geometry.tensorCoordinates (complement A x),
      Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ
  have hAngle : Continuous angle :=
    continuous_const.sub ((hTC.comp (hB.comp continuous_fst)).inner (hTC.comp hRotB))
  have hw : Measurable w := h.1.continuous.measurable.mul hW
  have hJmeas : Measurable J :=
    (((h.1.continuous.measurable.mul hF).comp measurable_fst).mul (hw.comp hRot.measurable)).mul hAngle.measurable
  let φ : S × G → Amb n × G := Prod.map (radial n) id
  have hφ : Measurable φ := (continuous_radial n).measurable.prodMap measurable_id
  have hMap : (omegaS.prod μ).map φ = (round n).prod μ := by
    rw [← Measure.map_prod_map omegaS μ (continuous_radial n).measurable measurable_id, Measure.map_id]
    rfl
  have hJintsm : Integrable (J ∘ φ) (omegaS.prod μ) := by
    let ψ : Amb n × G → ℝ := fun (x,g) => ρ x * ρ ((g : End n) x) * angle (x,g)
    have hψ : Continuous ψ :=
      ((h.1.continuous.comp continuous_fst).mul (h.1.continuous.comp hRot)).mul hAngle
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hψ.comp ((continuous_radial n).prodMap continuous_id)).continuousOn
    refine Integrable.of_bound (hJmeas.comp hφ).aestronglyMeasurable (M^2*C) ?_
    apply Eventually.of_forall
    rintro ⟨x,g⟩
    have h₀ := hFb (radial n x) (norm_radial x)
    have h₁ := hWb ((g : End n) (radial n x)) (by rw [Unitary.norm_map]; exact norm_radial x)
    have hM := (abs_nonneg _).trans h₀
    have hC' : |ψ (radial n x,g)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact hC (x,g) (mem_univ _)
    change ‖(ρ (radial n x) * F (radial n x)) *
      (ρ ((g : End n) (radial n x)) * W ((g : End n) (radial n x))) *
        angle (radial n x,g)‖ ≤ M^2*C
    rw [show (ρ (radial n x) * F (radial n x)) *
        (ρ ((g : End n) (radial n x)) * W ((g : End n) (radial n x))) *
        angle (radial n x,g) =
      (F (radial n x) * W ((g : End n) (radial n x))) * ψ (radial n x,g) by
        unfold ψ
        ring, Real.norm_eq_abs, abs_mul, abs_mul, pow_two]
    exact mul_le_mul (mul_le_mul h₀ h₁ (abs_nonneg _) hM) hC'
      (abs_nonneg _) (mul_nonneg hM hM)
  have hJint : Integrable J ((round n).prod μ) := by
    rw [← hMap]
    exact (integrable_map_measure hJmeas.aestronglyMeasurable hφ.aemeasurable).2 hJintsm
  change (∫ x, ∫ g, J (x,g) ∂μ ∂round n) = _
  rw [← integral_prod _ hJint, ← hMap, integral_map hφ.aemeasurable hJmeas.aestronglyMeasurable]
  unfold RoundNormal.angularI RoundNormal.pairMeasure
  let ρ₀ : S → ℝ := ρ ∘ radial n
  have hρm : Measurable ρ₀ := (h.1.continuous.comp (continuous_radial n)).measurable
  have hρ₀ (x : S) : 0 ≤ ρ₀ x := (h.2.2.2 (radial n x) (norm_radial x)).1.le
  change (∫ p, J (φ p) ∂omegaS.prod μ) =
    ∫ p, (F ∘ radial n) p.1 * (W ∘ radial n) (L.roundRotation p.2 p.1) *
      RoundNormal.rotationTangentAngle n hn A p
      ∂weightedRotationMeasure omegaS μ (fun g x => L.roundRotation g x) ρ₀
  rw [integral_weightedRotationMeasure omegaS μ _ ρ₀ hρm (roundRotation_measurable L) hρ₀]
  apply integral_congr_ae
  apply Eventually.of_forall
  rintro ⟨x,g⟩
  have hx : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
    let Gg := Unitary.linearIsometryEquiv g
    change Gg (Real.sqrt n • x.val) = Real.sqrt n • Gg x.val
    exact map_smul Gg _ _
  change (ρ*F) (radial n x) * w ((g : End n) (radial n x)) * (1 -
    ⟪Geometry.tensorCoordinates (complement A (radial n x)),
        Geometry.tensorCoordinates (rotateTensor g (complement A) (radial n x))⟫_ℝ) =
        ρ₀ x * ρ₀ (L.roundRotation g x) * (F (radial n x) * W (radial n (L.roundRotation g x)) *
          RoundNormal.rotationTangentAngle n hn A (x,g))
  rw [actual_stress_center_pair_angle hn h x g, hx]
  simp only [w, ρ₀, Pi.mul_apply, Function.comp_def]
  ring


theorem heatAngle_pair (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    (hF : Measurable F) (hF0 : Bounded H F) (hw : Measurable w) (hb : Bounded M w) :
    (∫ x, F x * heatAngle hn l ρ A w x ∂weighted ρ) =
      RoundNormal.angularI n hn ρ A l (F ∘ radial n) (w ∘ radial n) := by
  rw [weighted_integral_eq_mul h,← rotation_pair hn h hl hw hF
    (M := max H M) (fun x hx => (hF0 x hx).trans (le_max_left _ _))
    (fun x hx => (hb x hx).trans (le_max_right _ _))]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  rw [angle_row hn l h hw hb hx,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  simp only [tangentLoss,Pi.mul_apply,mul_assoc]

end YauGap.Transfer
