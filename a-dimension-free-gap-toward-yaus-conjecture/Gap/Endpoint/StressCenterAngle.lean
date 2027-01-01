module

public import Gap.Endpoint.StressCenterProjection
public import Gap.Angular.ActualAngleComparison

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Set Geometry InnerProductSpace Metric
open scoped Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The two actual Hilbert representations of a two-tensor give the
same scalar pairing. -/
theorem round_tensor_coordinates_pair_eq (S T : End n) :
    ⟪Geometry.tensorCoordinates S, Geometry.tensorCoordinates T⟫_ℝ =
      ⟪YauGap.tensorCoordinates (Heat.basis n) S, YauGap.tensorCoordinates (Heat.basis n) T⟫_ℝ := by
  let b := Heat.basis n
  rw [YauGap.inner_tensorCoordinates, PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  change (∑ j, ⟪b j, S (b i)⟫_ℝ * ⟪b j, T (b i)⟫_ℝ) = ⟪S (b i), T (b i)⟫_ℝ
  simp_rw [real_inner_comm (S (b i)) (b _)]
  exact b.sum_inner_mul_inner _ _

/-- The pullback pairing used in the center calculation is exactly the
rotation angle defined by the measurable normal-line law. -/
theorem actual_stress_center_pair_angle (hn : 0 < n)
    (h : SmoothPair ρ A) (x : sphere (0 : Amb n) 1) (g : RoundRotationGroup n) :
    1 - ⟪Geometry.tensorCoordinates (complement A (radial n x)),
      Geometry.tensorCoordinates (rotateTensor g (complement A) (radial n x))⟫_ℝ =
        RoundNormal.rotationTangentAngle n hn A (x,g) := by
  let L := roundRotationHeatLaw n hn
  let G := Unitary.linearIsometryEquiv g
  let z := L.roundRotation g x
  let B := complement A
  let b := Heat.basis n
  have hx : (g : End n) (radial n x) = radial n z := by
    change G (Real.sqrt n • x.val) = Real.sqrt n • G x.val
    exact map_smul G _ _
  obtain ⟨p, ν, _, _, _, _, hB⟩ := smoothPair_normal_sampling_unitSphere hn h
  have hRank (u : Amb n) :
      (star g : End n) * rankOne ℝ u u * (g : End n) =
        rankOne ℝ (G.symm u) (G.symm u) := by
    ext1 v
    change G.symm (⟪u, G v⟫_ℝ • u) = ⟪G.symm u, v⟫_ℝ • G.symm u
    rw [map_smul]
    have he := G.inner_map_map (G.symm u) v
    rw [G.apply_symm_apply] at he
    rw [he]
  have hOp : rotateTensor g B (radial n x) =
      ∑ i, p z i • rankOne ℝ (G.symm (ν z i)) (G.symm (ν z i)) := by
    unfold rotateTensor B
    rw [hx, ← hB z, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have he : (star g : End n) * (p z i • rankOne ℝ (ν z i) (ν z i)) * (g : End n) =
        p z i • ((star g : End n) * rankOne ℝ (ν z i) (ν z i) * (g : End n)) := by
      ext1 u
      change (star g : End n) (p z i • rankOne ℝ (ν z i) (ν z i) ((g : End n) u)) =
        p z i • (star g : End n) (rankOne ℝ (ν z i) (ν z i) ((g : End n) u))
      rw [map_smul]
    rw [he,hRank]
  have hC₁ := tensorCoordinates_of_lineMoment b (p x) (ν x) (B (radial n x)) (hB x).symm
  have hC₂ := tensorCoordinates_of_lineMoment b (p z) (ν z) (B (radial n z)) (hB z).symm
  have hC₃ := tensorCoordinates_of_lineMoment b (p z) (fun i => G.symm (ν z i))
    (rotateTensor g B (radial n x)) hOp
  rw [round_tensor_coordinates_pair_eq]
  unfold RoundNormal.rotationTangentAngle
  change 1 - ⟪tensorCoordinates b (B (radial n x)), tensorCoordinates b (rotateTensor g B (radial n x))⟫_ℝ =
    1 - ⟪tensorRotation G (tensorCoordinates b (B (radial n x))), tensorCoordinates b (B (radial n z))⟫_ℝ
  rw [hC₁,hC₂,hC₃]
  congr 1
  have hh := (tensorRotation G).inner_map_map (lineMoment (p x) (ν x))
    (lineMoment (p z) (fun i => G.symm (ν z i)))
  simp_rw [tensorRotation_lineMoment] at hh
  have hh' : G ∘ (fun i => G.symm (ν z i)) = ν z := funext fun i => G.apply_symm_apply _
  rw [hh'] at hh
  rw [tensorRotation_lineMoment]
  exact hh.symm

/-- The double-time integral produced by the intermediate-center
calculation is the same (I_{2t}(W,W)) used in the angular estimates. -/
theorem stress_center_double_angle_eq_angularI_bounded (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {W : Amb n → ℝ} (hW : Measurable W) {M : ℝ}
    (hWb : ∀ x, ‖x‖ = Real.sqrt n → |W x| ≤ M) :
    let w := ρ * W
    (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (complement A x),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law t ∂round n) =
      RoundNormal.angularI n hn ρ A t (W ∘ radial n) (W ∘ radial n) := by
  let S := sphere (0 : Amb n) 1
  let G := RoundRotationGroup n
  let ω := Rotation.sphericalProbability (Amb n)
  let L := roundRotationHeatLaw n hn
  let μ := L.law t
  let _ : IsProbabilityMeasure μ := L.probability t ht
  let _ : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let _ : SFinite μ := inferInstance
  let w := ρ * W
  let J : Amb n × G → ℝ := fun (x,g) => w x * w ((g : End n) x) *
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
    ((hw.comp measurable_fst).mul (hw.comp hRot.measurable)).mul hAngle.measurable
  let φ : S × G → Amb n × G := Prod.map (radial n) id
  have hφ : Measurable φ := (continuous_radial n).measurable.prodMap measurable_id
  have hMap : (ω.prod μ).map φ = (round n).prod μ := by
    rw [← Measure.map_prod_map ω μ (continuous_radial n).measurable measurable_id, Measure.map_id]
    rfl
  have hJintsm : Integrable (J ∘ φ) (ω.prod μ) := by
    let ψ : Amb n × G → ℝ := fun (x,g) => ρ x * ρ ((g : End n) x) * angle (x,g)
    have hψ : Continuous ψ :=
      ((h.1.continuous.comp continuous_fst).mul (h.1.continuous.comp hRot)).mul hAngle
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hψ.comp ((continuous_radial n).prodMap continuous_id)).continuousOn
    refine Integrable.of_bound (hJmeas.comp hφ).aestronglyMeasurable (M^2*C) ?_
    apply Eventually.of_forall
    rintro ⟨x,g⟩
    have h₀ := hWb (radial n x) (norm_radial x)
    have h₁ := hWb ((g : End n) (radial n x)) (by rw [Unitary.norm_map]; exact norm_radial x)
    have hM := (abs_nonneg _).trans h₀
    have hC' : |ψ (radial n x,g)| ≤ C := by
      rw [← Real.norm_eq_abs]
      exact hC (x,g) (mem_univ _)
    change ‖(ρ (radial n x) * W (radial n x)) *
      (ρ ((g : End n) (radial n x)) * W ((g : End n) (radial n x))) *
        angle (radial n x,g)‖ ≤ M^2*C
    rw [show (ρ (radial n x) * W (radial n x)) *
        (ρ ((g : End n) (radial n x)) * W ((g : End n) (radial n x))) *
        angle (radial n x,g) =
      (W (radial n x) * W ((g : End n) (radial n x))) * ψ (radial n x,g) by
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
  change (∫ p, J (φ p) ∂ω.prod μ) =
    ∫ p, (W ∘ radial n) p.1 * (W ∘ radial n) (L.roundRotation p.2 p.1) *
      RoundNormal.rotationTangentAngle n hn A p
      ∂weightedRotationMeasure ω μ (fun g x => L.roundRotation g x) ρ₀
  rw [integral_weightedRotationMeasure ω μ _ ρ₀ hρm (roundRotation_measurable L) hρ₀]
  apply integral_congr_ae
  apply Eventually.of_forall
  rintro ⟨x,g⟩
  have hx : (g : End n) (radial n x) = radial n (L.roundRotation g x) := by
    let Gg := Unitary.linearIsometryEquiv g
    change Gg (Real.sqrt n • x.val) = Real.sqrt n • Gg x.val
    exact map_smul Gg _ _
  change w (radial n x) * w ((g : End n) (radial n x)) * (1 -
    ⟪Geometry.tensorCoordinates (complement A (radial n x)),
        Geometry.tensorCoordinates (rotateTensor g (complement A) (radial n x))⟫_ℝ) =
        ρ₀ x * ρ₀ (L.roundRotation g x) * (W (radial n x) * W (radial n (L.roundRotation g x)) *
          RoundNormal.rotationTangentAngle n hn A (x,g))
  rw [actual_stress_center_pair_angle hn h x g, hx]
  simp only [w, ρ₀, Pi.mul_apply, Function.comp_def]
  ring

theorem stress_center_double_angle_eq_angularI (hn : 0 < n)
    (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    {W : Amb n → ℝ} (hW : Continuous W) :
    let w := ρ * W
    (∫ x, ∫ g : RoundRotationGroup n, w x * w ((g : End n) x) *
      (1 - ⟪Geometry.tensorCoordinates (complement A x),
        Geometry.tensorCoordinates (rotateTensor g (complement A) x)⟫_ℝ)
      ∂(roundRotationHeatLaw n hn).law t ∂round n) =
      RoundNormal.angularI n hn ρ A t (W ∘ radial n) (W ∘ radial n) := by
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hW.continuousOn
  exact stress_center_double_angle_eq_angularI_bounded hn h ht hW.measurable
    (fun x hx => by rw [← Real.norm_eq_abs]; exact hM x (by simpa [Metric.mem_sphere] using hx))

/-- The round-volume loss of the intermediate centers in (P:25), directly
in terms of the measured normal-line angle of the bounded cutoff stress. -/
theorem stress_exceptional_projection_center_angularI (hn : 0 < n) (h : SmoothPair ρ A)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {W : Amb n → ℝ} (hW : Measurable W)
    {M : ℝ} (hWb : ∀ x, ‖x‖ = Real.sqrt n → |W x| ≤ M)
    (hW₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ W x) :
    let w := ρ * W
    let p := centerNormalMass hn t w
    let N := centerNormalMoment hn t w (complement A)
    let D := {x | a < p x - ‖N x‖ ^ 2 / p x}
    (round n).real D ≤
      RoundNormal.angularI n hn ρ A (2*t) (W ∘ radial n) (W ∘ radial n) / a^2 := by
  have hBound := stress_exceptional_projection_center_volume_bounded hn h ht ha hW hWb hW₀
  have hEqual := stress_center_double_angle_eq_angularI_bounded hn h
    (show 0 < 2*t by positivity) hW hWb
  dsimp only at hBound hEqual ⊢
  rwa [← hEqual]

end YauGap.Endpoint
