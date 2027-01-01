module

public import Gap.Moving.ActualAngularInitialBudget
public import Gap.Angular.SingleBandVolumeTime
public import Gap.Moving.WeakCutoffKilling

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Comparison YauGap.Selection

/-- Multiplication by the genuine obstacle recovers the relative
weight derivative energy exactly, including its vanishing contact set. -/
theorem obstacleNormalizedGradient_energy_identity {n : ℕ} {ρ : Amb n → ℝ}
    {A : Amb n → End n} (p : RoundDensityBounds ρ) (b : ℝ) (u : RoundDomain n) (x : Amb n) :
    let W := obstacleWeight b (weightedH2Value p u) x
    let D := W⁻¹ • obstacleWeightedGrad b p u x
    W*⟪A x D,D⟫_ℝ = obstacleRelativeEnergy b p A u x := by
  dsimp only [obstacleRelativeEnergy]
  let W := obstacleWeight b (weightedH2Value p u) x
  let w := obstacleWeightedGrad b p u x
  change W*⟪A x (W⁻¹ • w),W⁻¹ • w⟫_ℝ = ⟪A x w,w⟫_ℝ/W
  by_cases h : W = 0
  · simp [h]
  · rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp [h]

set_option maxHeartbeats 1500000 in
/-- The original relative obstacle derivative spends a bounded total
logarithmic energy in the physical central band. -/
theorem actual_obstacle_relative_time_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) {K : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (roundH2Gradient B.u y),roundH2Gradient B.u y⟫_ℝ ∂weighted ρ) ≤ 9*K) :
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let D x := (W x)⁻¹ • obstacleWeightedGrad b B.p B.u x
    (∫⁻ w in Iic (Real.log T), ∫⁻ x, ENNReal.ofReal (⟪A x (D x),D x⟫_ℝ)
      ∂B.law.restrict (B.central (Real.exp w))) ≤
      ENNReal.ofReal (commonBandLength c C*(144*M^2*K)) := by
  let τ := weighted ρ
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let G := obstacleWeightedGrad b B.p B.u
  let D := fun x => (W x)⁻¹ • G x
  let R := obstacleRelativeEnergy b B.p A B.u
  have huM : ∀ᵐ x ∂τ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with x h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hWi := obstacleWeight_integrable B.p pair B.u b M huM
  have hG := (obstacleWeightedGrad_integrable B.p pair B.u (b := b) huM).aestronglyMeasurable
  have hD : AEStronglyMeasurable D τ := hWi.aemeasurable.inv.aestronglyMeasurable.smul hG
  have hAct : Continuous (fun z : End n × Amb n => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hA : AEStronglyMeasurable (fun x => A x (D x)) τ :=
    (hAct.measurable.comp_aemeasurable
      (pair.2.1.continuous.measurable.aemeasurable.prodMk hD.aemeasurable)).aestronglyMeasurable
  have hF : AEMeasurable (fun x => ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ) τ :=
    (hA.inner hD).aemeasurable.ennreal_ofReal
  have hRi : Integrable R τ := obstacleRelativeEnergy_integrable B.p pair B.u b M huM
  have hRp : 0 ≤ᵐ[τ] R := obstacleRelativeEnergy_nonneg B.p pair B.u b
  have hWlaw : B.law = τ.withDensity (fun x => ENNReal.ofReal (W x)) := rfl
  have hMeasure (w : ℝ) (hw : w ≤ Real.log T) :
      (∫⁻ x, ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ ∂B.law.restrict (B.central (Real.exp w))) =
        ENNReal.ofReal (∫ x in B.central (Real.exp w), R x ∂τ) := by
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    let S := B.central (Real.exp w)
    have hS := B.measurable_central ht
    rw [hWlaw,setLIntegral_withDensity_eq_lintegral_mul₀ hWi.aemeasurable.ennreal_ofReal hF hS,
      ofReal_integral_eq_lintegral_ofReal hRi.integrableOn (ae_restrict_of_ae hRp)]
    apply lintegral_congr_ae
    exact ae_of_all _ fun x => by
      change ENNReal.ofReal (W x)*ENNReal.ofReal ⟪A x (D x),D x⟫_ℝ = _
      rw [← ENNReal.ofReal_mul (obstacleWeight_nonneg _ _ _)]
      exact congrArg ENNReal.ofReal (obstacleNormalizedGradient_energy_identity B.p b B.u x)
  have hLog := actual_single_band_log_volume_integral hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hTU B.hc B.hcc pair.2.2.1.2.1 hRi hRp
  have he : {r : ℝ | Real.exp r ≤ T} = Iic (Real.log T) := by
    ext w
    exact (Real.le_log_iff_exp_le B.hT).symm
  rw [he] at hLog
  have hR₀ : ∀ᵐ w ∂volume.restrict (Iic (Real.log T)), 0 ≤ ∫ x in B.central (Real.exp w), R x ∂τ :=
    ae_of_all _ fun _ => integral_nonneg_of_ae (ae_restrict_of_ae hRp)
  have hOcc := lintegral_congr_ae ((ae_restrict_mem (μ := volume) measurableSet_Iic).mono hMeasure)
  refine hOcc.le.trans ?_
  have hLog₁ : Integrable (fun w => ∫ x in B.central (Real.exp w), R x ∂τ)
      (volume.restrict (Iic (Real.log T))) := hLog.1
  have hLog₂ : (∫ w in Iic (Real.log T), ∫ x in B.central (Real.exp w), R x ∂τ) ≤
      commonBandLength c C * ∫ x, R x ∂τ := hLog.2
  rw [← ofReal_integral_eq_lintegral_ofReal hLog₁ hR₀]
  have hRel := (actual_obstacle_mass_budget hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq hqK B.hu hE).2.2.1
  exact ENNReal.ofReal_le_ofReal (hLog₂.trans (mul_le_mul_of_nonneg_left hRel
    (commonBandLength_nonneg B.hc B.hcc)))

end YauGap.Moving
