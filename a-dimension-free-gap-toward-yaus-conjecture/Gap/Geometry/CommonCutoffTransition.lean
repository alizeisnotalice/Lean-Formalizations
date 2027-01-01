module
public import Gap.Geometry.CommonWeightGradientBudget
public import Gap.Geometry.CommonPrimitiveHighBounds
public import Gap.Geometry.CommonHighCutoffJet

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric InnerProductSpace YauGap.Endpoint YauGap.Moving YauGap.Heat
  YauGap.Selection YauGap.Transport
open scoped ContDiff Topology NNReal InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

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
set_option maxHeartbeats 1200000 in
theorem common_cutoff_transition_bound (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    (K : ι → ℝ) (hK : ∀ i ∈ Q.indices, ‖weightedH2Value p (Q.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ Q.indices, (∫ x,⟪A x (roundH2Gradient (Q.component i).u x),
      roundH2Gradient (Q.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U)
    {D₀ : ℝ≥0} (hD₀ : LipschitzWith D₀ Real.smoothTransition)
    {J : Amb n → ℝ} {dJ : Amb n → Amb n} {F G : ℝ}
    (hF : 0 ≤ F) (hG : 0 ≤ G) :
    let τ := weighted ρ
    let v := Q.scale t
    let χ := sharpHighMovingCutoff s t v
    let W := Q.weight
    let D := commonGradient Q
    let C := (68*(D₀:ℝ)/Real.log 2)/Real.sqrt t
    (∀ x, ‖x‖ = Real.sqrt n → (t^18)⁻¹ ≤ v x/s → |J x| ≤ F ∧ ‖dJ x‖ ≤ G) →
      |∫ y, J y*⟪D y,A y (-gradS χ y)⟫_ℝ ∂τ| ≤ (145/2:ℝ)*F*C*commonWeightEnergyBudget Q K ∧
      |∫ y, W y*⟪-gradS χ y,A y (dJ y)⟫_ℝ ∂τ| ≤ G*C*commonWeightEnergyBudget Q K := by
  let τ := weighted ρ
  let v := Q.scale t
  let χ := sharpHighMovingCutoff s t v
  let W := Q.weight
  let D := commonGradient Q
  let C := (68*(D₀:ℝ)/Real.log 2)/Real.sqrt t
  have hC : 0 ≤ C := by
    unfold C
    exact div_nonneg (div_nonneg (mul_nonneg (by norm_num) D₀.coe_nonneg) (Real.log_pos (by norm_num : (1:ℝ)<2)).le)
      (Real.sqrt_nonneg _)
  change (∀ x, ‖x‖ = Real.sqrt n → (t^18)⁻¹ ≤ v x/s → |J x| ≤ F ∧ ‖dJ x‖ ≤ G) →
    |∫ y, J y*⟪D y,A y (-gradS χ y)⟫_ℝ ∂τ| ≤ (145/2:ℝ)*F*C*commonWeightEnergyBudget Q K ∧
    |∫ y, W y*⟪-gradS χ y,A y (dJ y)⟫_ℝ ∂τ| ≤ G*C*commonWeightEnergyBudget Q K
  intro hHigh
  have hWi : Integrable W τ := by
    let : IsProbabilityMeasure τ := pair.2.2.1.1
    have hW := Q.weight_bounded hs.le
    exact Integrable.of_bound hW.2.1 _ (hW.2.2.mono fun x hx => by rwa [Real.norm_of_nonneg (hW.1 x)])
  obtain ⟨hAi,hAbsD,hWt⟩ := common_weight_gradient_budget Q hs K hK hE
  constructor
  · refine (abs_integral_le_of_ae_bound (hAi.const_mul (F*C)) ?_).trans ?_
    · filter_upwards [pair.2.2.1.2.1,pair.2.2.1.2.2.2.1] with y hy hAy
      have hG' := actual_common_high_cutoff_gradient Q hs ht htU hD₀ hy
      change ‖gradS χ y‖ ≤ C at hG'
      have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hy).2.2.1.continuous.continuousAt (x := y)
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
      have hG' := actual_common_high_cutoff_gradient Q hs ht htU hD₀ hy
      change ‖gradS χ y‖ ≤ C at hG'
      have hv := (Q.spatial hs ht (by linarith only [ht,htU]) hy).2.2.1.continuous.continuousAt (x := y)
      have hW : 0 ≤ W y := (Q.weight_bounded hs.le).1 y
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
      exact (mul_le_mul_of_nonneg_left hWt (mul_nonneg hG hC)).trans_eq (by ring)

end YauGap.Geometry
