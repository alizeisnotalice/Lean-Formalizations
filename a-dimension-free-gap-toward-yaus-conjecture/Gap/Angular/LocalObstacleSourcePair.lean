module

public import Gap.Angular.DyadicObstacleMultiplier
public import Gap.Angular.AngularIntegrals

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 450000 in
/-- A bounded measurable band multiplier preserves the actual localized
vector-source bound from the weak quartic obstacle. -/
theorem obstacle_vector_source_weighted_local_cost (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (huM : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M)
    {Y : Amb n → Amb n} (hY : Continuous Y) (S : Set (Amb n))
    {χ : Amb n → ℝ} (hχ : AEStronglyMeasurable χ ((weighted ρ).restrict S))
    (hχB : ∀ᵐ x ∂(weighted ρ).restrict S, |χ x| ≤ 1) :
    let τ := weighted ρ
    let μ := τ.restrict S
    let W := obstacleWeight b (weightedH2Value p u)
    let E := obstacleRelativeEnergy b p A u
    let dW := obstacleWeightedGrad b p u
    |∫ x, χ x*⟪A x (dW x),Y x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x,E x ∂μ)*Real.sqrt (∫ x,W x*‖Y x‖^2 ∂μ) := by
  let τ := weighted ρ
  let μ := τ.restrict S
  let W := obstacleWeight b (weightedH2Value p u)
  let E := obstacleRelativeEnergy b p A u
  let dW := obstacleWeightedGrad b p u
  let D x := Real.sqrt (E x)
  let V x := Real.sqrt (W x*‖Y x‖^2)
  let H x := ⟪A x (dW x),Y x⟫_ℝ
  have hEτ : Integrable E τ := obstacleRelativeEnergy_integrable p h u b M huM
  have hE : Integrable E μ := hEτ.restrict
  have hE0 : ∀ᵐ x ∂μ, 0 ≤ E x := ae_restrict_of_ae (obstacleRelativeEnergy_nonneg p h u b)
  have hD : MemLp D 2 μ := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hE.aestronglyMeasurable)).mpr ?_
    exact hE.congr (hE0.mono fun x hx ↦ (Real.sq_sqrt hx).symm)
  have hWeight : Integrable (fun x ↦ W x*‖Y x‖^2) μ := by
    have hv : Integrable (fun x ↦ ‖Y x‖^2) τ := h.2.2.1.integrable (hY.norm.pow 2)
    simpa only [W,obstacleWeight,posPow,one_mul] using (obstacle_posPow_integrable_mul p u b M huM 4 1 hv).restrict (s := S)
  have hV : MemLp V 2 μ := by
    refine (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hWeight.aestronglyMeasurable)).mpr ?_
    exact hWeight.congr (ae_of_all _ fun x ↦ (Real.sq_sqrt (mul_nonneg (obstacleWeight_nonneg _ _ _) (sq_nonneg _))).symm)
  have hDom : ∀ᵐ x ∂μ, |H x| ≤ D x*V x := by
    filter_upwards [ae_restrict_of_ae (s := S) h.2.2.1.2.2.2.1] with x hx
    let z := max (weightedH2Value p u x-b) 0
    have hz : 0 ≤ z := le_max_right _ _
    have hW0 : 0 ≤ W x := obstacleWeight_nonneg _ _ _
    have hSquare : V x = Real.sqrt (W x)*‖Y x‖ := by
      unfold V
      rw [Real.sqrt_mul hW0,Real.sqrt_sq (norm_nonneg _)]
    rw [hSquare]
    by_cases hZero : W x = 0
    · have hz₀ : z = 0 := by
        by_contra hnz
        exact (pow_ne_zero 4 hnz) hZero
      have hd₀ : dW x = 0 := by
        change (4*z^3) • (roundH2Gradient u x) = 0
        rw [hz₀]
        simp
      simp [H,hd₀,hZero]
    · have hPos := lt_of_le_of_ne hW0 (Ne.symm hZero)
      have hCS := positiveSymmetric_abs_inner_le (A x) hx.2.1 hx.2.2.1 (dW x) (Y x)
      have hYnorm : Real.sqrt ⟪A x (Y x),Y x⟫_ℝ ≤ ‖Y x‖ := by
        have hp := Real.sqrt_le_sqrt (hx.2.2.2.1 (Y x))
        rw [Real.sqrt_sq (norm_nonneg _)] at hp
        exact hp
      have hr : D x*Real.sqrt (W x) = Real.sqrt ⟪A x (dW x),dW x⟫_ℝ := by
        change Real.sqrt (⟪A x (dW x),dW x⟫_ℝ/W x)*Real.sqrt (W x) = _
        rw [← Real.sqrt_mul (div_nonneg (hx.2.2.1 _) hW0)]
        congr 1
        field_simp [hZero]
      rw [← mul_assoc,hr]
      exact hCS.trans (mul_le_mul_of_nonneg_left hYnorm (Real.sqrt_nonneg _))
  have hGrad : AEStronglyMeasurable (roundH2Gradient u : Amb n → Amb n) μ :=
    ((Lp.aestronglyMeasurable (weightedH2Gradient p u)).congr
      (weightedH2Gradient_ae p u)).mono_measure Measure.restrict_le_self
  have hdmeas : AEStronglyMeasurable dW μ := by
    change AEStronglyMeasurable (fun x ↦
      (4*posPow 3 (weightedH2Value p u x-b)) • roundH2Gradient u x) μ
    have hU : AEStronglyMeasurable (weightedH2Value p u : Amb n → ℝ) μ :=
      (Lp.aestronglyMeasurable _).mono_measure Measure.restrict_le_self
    exact (((continuous_posPow 3).comp_aestronglyMeasurable
      (hU.sub aestronglyMeasurable_const)).const_mul 4).smul hGrad
  have hApply : AEStronglyMeasurable (fun x : Amb n ↦ A x (dW x)) μ := by
    have hAc : AEStronglyMeasurable A μ := h.2.1.continuous.aestronglyMeasurable
    exact (ContinuousLinearMap.apply ℝ (Amb n)).aestronglyMeasurable_comp₂ hdmeas hAc
  have hHm : AEStronglyMeasurable H μ := hApply.inner hY.aestronglyMeasurable
  have hDV : Integrable (fun x ↦ D x*V x) μ := hD.integrable_mul hV
  have hχDom : ∀ᵐ x ∂μ, |χ x*H x| ≤ D x*V x := by
    filter_upwards [hχB,hDom] with x hχx hHx
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hχx).trans hHx
  have hHI : Integrable (fun x ↦ χ x*H x) μ :=
    hDV.mono' (hχ.mul hHm) (hχDom.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  have hCS := integral_abs_mul_le_sqrt_mul_sqrt hD hV
  have hDC : (∫ x,D x^2 ∂μ) = ∫ x,E x ∂μ :=
    integral_congr_ae (hE0.mono fun x hx ↦ Real.sq_sqrt hx)
  have hVC : (∫ x,V x^2 ∂μ) = ∫ x,W x*‖Y x‖^2 ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ Real.sq_sqrt (mul_nonneg (obstacleWeight_nonneg _ _ _) (sq_nonneg _)))
  rw [hDC,hVC] at hCS
  simp only [D,V,abs_of_nonneg (Real.sqrt_nonneg _)] at hCS
  exact abs_integral_le_integral_abs.trans ((integral_mono_ae hHI.abs hDV hχDom).trans hCS)

set_option maxHeartbeats 450000 in
/-- The actual vector-source term from the weak quartic obstacle. The
second factor is precisely the weighted trace on the testing band. -/
theorem obstacle_vector_source_local_cost (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (u : RoundDomain n) (b M : ℝ)
    (huM : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ M)
    {Y : Amb n → Amb n} (hY : Continuous Y) (S : Set (Amb n)) :
    let τ := weighted ρ
    let μ := τ.restrict S
    let W := obstacleWeight b (weightedH2Value p u)
    let E := obstacleRelativeEnergy b p A u
    let dW := obstacleWeightedGrad b p u
    |∫ x, ⟪A x (dW x),Y x⟫_ℝ ∂μ| ≤
      Real.sqrt (∫ x,E x ∂μ)*Real.sqrt (∫ x,W x*‖Y x‖^2 ∂μ) := by
  simpa only [one_mul] using obstacle_vector_source_weighted_local_cost p h u b M huM hY S
    (χ := fun _ ↦ (1:ℝ)) aestronglyMeasurable_const (ae_of_all _ fun _ ↦ by norm_num)

end YauGap.Geometry
