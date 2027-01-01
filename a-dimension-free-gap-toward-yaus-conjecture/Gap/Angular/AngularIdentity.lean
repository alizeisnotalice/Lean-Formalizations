module

public import Gap.Angular.ActualAngularEnergy
public import Gap.Core.Poisson.Solution

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem mixedEnergy_sub_left_smooth (h : SmoothPair ρ A) {u v G : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hG : ContDiff ℝ ∞ G) :
    mixedEnergy (weighted ρ) A (u-v) G =
      mixedEnergy (weighted ρ) A u G - mixedEnergy (weighted ρ) A v G := by
  have hInt {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
      Integrable (fun x ↦ ⟪A x (gradient f x),gradient G x⟫_ℝ) (weighted ρ) :=
    h.2.2.1.integrable ((h.2.1.continuous.clm_apply (contDiff_gradient hf).continuous).inner
      (contDiff_gradient hG).continuous)
  unfold mixedEnergy
  rw [← integral_sub (hInt hu) (hInt hv)]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    have hD : gradient (u-v) x = gradient u x-gradient v x := by
      unfold gradient
      rw [fderiv_sub (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),map_sub]
    change ⟪A x (gradient (u-v) x),gradient G x⟫_ℝ =
      ⟪A x (gradient u x),gradient G x⟫_ℝ - ⟪A x (gradient v x),gradient G x⟫_ℝ
    rw [hD,map_sub,inner_sub_left]

theorem angular_energy_identity_of_potential (hn : 0 < n) (h : SmoothPair ρ A)
    {t : ℝ} (ht : 0 < t) {u G : Amb n → ℝ}
    (hu : ContDiff ℝ ∞ u) (hG : ContDiff ℝ ∞ G)
    (hU : ∀ x, ‖x‖ = Real.sqrt n → lapS u x = (∫ y,G y ∂weighted ρ) - ρ x*G x) :
    let f := fun x ↦ ρ x*G x
    let P := scalarRotationHeat hn (Real.toNNReal t)
    chargeAngularAt hn (Real.toNNReal t) ρ A G =
      normalDefect ρ A G +
        (chargeCorrectedPair hn 0 ρ A G u - chargeCorrectedPair hn (Real.toNNReal t) ρ A G u) -
        2 * mixedEnergy (weighted ρ) A (u - P u) G +
        (∫ x, G x * roundHeatPrimitive n t f x ∂weighted ρ) -
        t * (∫ x, G x ∂weighted ρ)^2 := by
  dsimp only
  let f := fun x ↦ ρ x*G x
  let μ := ∫ x, G x ∂weighted ρ
  let T := Real.toNNReal t
  let v := scalarRotationHeat hn T u
  let w := u-v
  have hv : ContDiff ℝ ∞ v := scalarRotationHeat_contDiff hn T hu
  have hw : ContDiff ℝ ∞ w := hu.sub hv
  have hf : Continuous f := h.1.continuous.mul hG.continuous
  have hW0 : (∫ x, w x ∂round n) = 0 := by
    have hVol := isotropic_round_stress hn
    change (∫ x, u x-v x ∂round n) = 0
    rw [integral_sub (hVol.integrable hu.continuous) (hVol.integrable hv.continuous),
      scalarRotationHeat_mean hn T hu.continuous,sub_self]
  have hGreen : (∫ x, ⟪gradS u x,gradS w x⟫_ℝ ∂round n) =
      (∫ x, G x * roundHeatPrimitive n t f x ∂weighted ρ) - t*μ^2 := by
    rw [round_green hn hu hw]
    have hb : (∫ x, w x * lapS u x ∂round n) = ∫ x, μ*w x - f x*w x ∂round n := by
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [hU x hx]
      change w x*(μ-f x) = _
      ring
    have hVol := isotropic_round_stress hn
    have h₁ : Integrable (fun x ↦ μ*w x) (round n) := hVol.integrable (hw.continuous.const_mul μ)
    have h₂ : Integrable (fun x ↦ f x*w x) (round n) := hVol.integrable (hf.mul hw.continuous)
    rw [hb,integral_sub h₁ h₂,integral_const_mul,hW0,mul_zero,zero_sub,neg_neg]
    let τ := weighted ρ
    have hInt : (∫ x, f x*w x ∂round n) = ∫ x, G x*w x ∂τ := by
      rw [weighted_integral_eq_mul h]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by unfold f; ring
    rw [hInt]
    have hJF : (∫ x, G x*roundHeatPrimitive n t f x ∂τ) =
        (∫ x, G x*w x ∂τ) + t*μ^2 := by
      calc
        _ = ∫ x, G x*w x + (t*μ)*G x ∂τ := by
          apply integral_congr_ae
          filter_upwards [h.2.2.1.2.1] with x hx
          rw [round_heat_primitive_charge hn ht hu hf hU hx]
          change G x*(w x+t*μ) = _
          ring
        _ = _ := by
          have h₁ : Integrable (fun x ↦ G x*w x) τ := h.2.2.1.integrable (hG.continuous.mul hw.continuous)
          have h₂ : Integrable (fun x ↦ (t*μ)*G x) τ := h.2.2.1.integrable (hG.continuous.const_mul (t*μ))
          rw [integral_add h₁ h₂,integral_const_mul]
          change _ + t*μ*μ = _
          ring
    linarith only [hJF]
  have hGrad : (∫ x, ⟪gradS u x,gradS w x⟫_ℝ ∂round n) =
      (∫ x, ⟪gradS u x,gradS u x⟫_ℝ ∂round n) -
      (∫ x, ⟪gradS u x,gradS v x⟫_ℝ ∂round n) := by
    have hVol := isotropic_round_stress hn
    have hDu := (contDiff_gradS hu).continuous
    have hDv := (contDiff_gradS hv).continuous
    unfold w
    rw [round_gradient_sub hu hv]
    simp only [Pi.sub_apply,inner_sub_right]
    exact integral_sub (hVol.integrable (hDu.inner hDu)) (hVol.integrable (hDu.inner hDv))
  have hE := mixedEnergy_sub_left_smooth h hu hv hG
  have hAt := charge_corrected_pairing hn h T hu hG hU
  have h0 := charge_corrected_pairing hn h 0 hu hG hU
  dsimp only at hAt h0
  simp only [funext (scalarRotationHeat_zero_apply hn u),chargeAngularAt_zero hn h hG.continuous] at h0
  change chargeAngularAt hn T ρ A G = normalDefect ρ A G +
    (chargeCorrectedPair hn 0 ρ A G u - chargeCorrectedPair hn T ρ A G u) -
    2 * mixedEnergy (weighted ρ) A w G + (∫ x,G x * roundHeatPrimitive n t f x ∂weighted ρ) -
    t*μ^2
  linarith only [hAt,h0,hGreen,hGrad,hE]

end YauGap.Geometry
