module

public import Gap.Moving.ObstacleAbsoluteGradient
public import Gap.Moving.SharpHighCutoffApprox
public import Gap.Moving.WeakCutoffEnergyIdentity

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The strict lower region is outside the support of the actual cutoff
gradient. -/
theorem sharpHighMovingCutoff_grad_zero_low {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {v : Amb n → ℝ} {x : Amb n} (hv : ContinuousAt v x) (hLow : v x/s < (t^18)⁻¹) :
    gradS (sharpHighMovingCutoff s t v) x = 0 := by
  have hZ : sharpHighMovingCutoff s t v =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [(hv.div_const s).eventually (gt_mem_nhds hLow)] with y hy
    exact sharpHighMovingCutoff_low hs ht hy.le
  unfold gradS gradient
  have he : fderiv ℝ (fun _ : Amb n => (0:ℝ)) x = 0 := (hasFDerivAt_const (c := (0:ℝ)) x).fderiv
  rw [hZ.fderiv_eq,he,map_zero,map_zero]

private theorem abs_integral_le_of_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hg : Integrable g μ) (hfg : ∀ᵐ x ∂μ, |f x| ≤ g x) :
    |∫ x, f x ∂μ| ≤ ∫ x, g x ∂μ := by
  have hPos : 0 ≤ᵐ[μ] g := hfg.mono fun x hx => (abs_nonneg _).trans hx
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  have hDom : (∫⁻ x, ENNReal.ofReal ‖f x‖ ∂μ) ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg hPos]
    exact lintegral_mono_ae (hfg.mono fun x hx => ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hx))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hDom).trans_eq
    (ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos))

set_option maxHeartbeats 1200000 in
/-- Bound the two actual derivative terms in (W:17) by the value and
gradient of its test on the upper transition region. -/
theorem actual_cutoff_transition_bound (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {D₀ : ℝ≥0} (hD₀ : LipschitzWith D₀ Real.smoothTransition)
    {J : Amb n → ℝ} {dJ : Amb n → Amb n} {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let τ := weighted ρ
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
    let χ := sharpHighMovingCutoff s t v
    let W := obstacleWeight b (weightedH2Value p u)
    let D := obstacleWeightedGrad b p u
    let C := (68*(D₀:ℝ)/Real.log 2)/Real.sqrt t
    (∀ x, ‖x‖ = Real.sqrt n → (t^18)⁻¹ ≤ v x/s → |J x| ≤ F ∧ ‖dJ x‖ ≤ G) →
      |∫ y, J y*⟪D y,A y (-gradS χ y)⟫_ℝ ∂τ| ≤ (145/2:ℝ)*F*C*M^2*K ∧
      |∫ y, W y*⟪-gradS χ y,A y (dJ y)⟫_ℝ ∂τ| ≤ G*C*M^2*K := by
  let τ := weighted ρ
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) t
  let χ := sharpHighMovingCutoff s t v
  let W := obstacleWeight b (weightedH2Value p u)
  let D := obstacleWeightedGrad b p u
  let C := (68*(D₀:ℝ)/Real.log 2)/Real.sqrt t
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) D₀.coe_nonneg) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (Real.sqrt_nonneg _)
  change (∀ x, ‖x‖ = Real.sqrt n → (t^18)⁻¹ ≤ v x/s → |J x| ≤ F ∧ ‖dJ x‖ ≤ G) →
    |∫ y, J y*⟪D y,A y (-gradS χ y)⟫_ℝ ∂τ| ≤ (145/2:ℝ)*F*C*M^2*K ∧
    |∫ y, W y*⟪-gradS χ y,A y (dJ y)⟫_ℝ ∂τ| ≤ G*C*M^2*K
  intro hHigh
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hWi := obstacleWeight_integrable p pair u b M huM
  have hAall := obstacleAbsoluteGradient_integrable_budget p pair u b M huM
  have hBud := actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE
  have hAbsD : (∫ y, ‖A y (D y)‖ ∂τ) ≤ (145/2:ℝ)*M^2*K := by
    refine hAall.2.trans ?_
    have hW := hBud.2.1
    have hE' := hBud.2.2.1
    linarith only [hW,hE']
  constructor
  · refine (abs_integral_le_of_ae_bound (hAall.1.const_mul (F*C)) ?_).trans ?_
    · filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
      have hG' := actual_sharpHighMovingCutoff_grad hn p pair hs hε hb hM u q hq hq₀ hu ht htU hD₀ hy
      change ‖gradS χ y‖ ≤ C at hG'
      have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
        (by linarith only [ht,htU]) hy).2.2.1.continuous.continuousAt (x := y)
      change |J y*⟪D y,A y (-gradS χ y)⟫_ℝ| ≤ F*C*‖A y (D y)‖
      by_cases h : (t^18)⁻¹ ≤ v y/s
      · have hi : ‖⟪A y (D y),-gradS χ y⟫_ℝ‖ ≤ ‖A y (D y)‖*C :=
          (norm_inner_le_norm (𝕜 := ℝ) (A y (D y)) (-gradS χ y)).trans
            (mul_le_mul_of_nonneg_left (by simpa only [norm_neg] using hG') (norm_nonneg _))
        rw [abs_mul,← hAy.2.1,← Real.norm_eq_abs (⟪A y (D y),-gradS χ y⟫_ℝ)]
        exact (mul_le_mul (hHigh y hy h).1 hi (norm_nonneg _) hF).trans_eq (by ring)
      · rw [sharpHighMovingCutoff_grad_zero_low hs ht hv (lt_of_not_ge h),neg_zero,map_zero,inner_zero_right,mul_zero,abs_zero]
        positivity
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hAbsD (mul_nonneg hF hC)).trans_eq (by ring)
  · refine (abs_integral_le_of_ae_bound (hWi.const_mul (G*C)) ?_).trans ?_
    · filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
      have hG' := actual_sharpHighMovingCutoff_grad hn p pair hs hε hb hM u q hq hq₀ hu ht htU hD₀ hy
      change ‖gradS χ y‖ ≤ C at hG'
      have hv := (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht
        (by linarith only [ht,htU]) hy).2.2.1.continuous.continuousAt (x := y)
      have hW : 0 ≤ W y := obstacleWeight_nonneg _ _ _
      change |W y*⟪-gradS χ y,A y (dJ y)⟫_ℝ| ≤ G*C*W y
      by_cases h : (t^18)⁻¹ ≤ v y/s
      · have hi : ‖⟪-gradS χ y,A y (dJ y)⟫_ℝ‖ ≤ C*G :=
          (norm_inner_le_norm _ _).trans (mul_le_mul (by rwa [norm_neg])
            ((admissible_norm_apply_le hAy).trans (hHigh y hy h).2) (norm_nonneg _) hC)
        rw [abs_mul,abs_of_nonneg hW,← Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hi hW).trans_eq (by ring)
      · rw [sharpHighMovingCutoff_grad_zero_low hs ht hv (lt_of_not_ge h),neg_zero,inner_zero_left,mul_zero,abs_zero]
        positivity
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hBud.2.1 (mul_nonneg hG hC)).trans_eq (by ring)

end YauGap.Moving
