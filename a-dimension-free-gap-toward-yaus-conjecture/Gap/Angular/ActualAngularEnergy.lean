module

public import Gap.Angular.ScalarChargeHeat
public import Gap.Endpoint.RoundResidual

open MeasureTheory Filter InnerProductSpace
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

open YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem tensorRotationHeat_add_fields (hn : 0 < n) (t : NNReal)
    {U V : Amb n → End n} (hU : Continuous U) (hV : Continuous V) :
    tensorRotationHeat hn t (U+V) = tensorRotationHeat hn t U + tensorRotationHeat hn t V := by
  funext x
  unfold tensorRotationHeat
  change (∫ g, rotateTensor g (U+V) x ∂tensorHeatLaw n hn t) =
    (∫ g, rotateTensor g U x ∂tensorHeatLaw n hn t) + ∫ g, rotateTensor g V x ∂tensorHeatLaw n hn t
  have hAdd (g : TensorRotationGroup n) : rotateTensor g (U+V) x = rotateTensor g U x + rotateTensor g V x := by
    simp only [rotateTensor, Pi.add_apply,mul_add,add_mul]
  simp_rw [hAdd]
  exact integral_add (rotateTensor_integrable hn t hU x) (rotateTensor_integrable hn t hV x)

theorem scalarCharge_pairings (hn : 0 < n) (h : SmoothPair ρ A)
    {u v G f' : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hG : ContDiff ℝ ∞ G) (hF' : Continuous f')
    (hMass : (∫ x, f' x ∂round n) = ∫ x, G x ∂weighted ρ)
    (hU : ∀ x, ‖x‖ = Real.sqrt n → lapS u x = (∫ y,G y ∂weighted ρ) - ρ x*G x)
    (hV : ∀ x, ‖x‖ = Real.sqrt n → lapS v x = (∫ y,G y ∂weighted ρ) - f' x) :
    let μ := ∫ x, G x ∂weighted ρ
    let T := ∫ x, (ρ x*G x) * f' x ∂round n
    roundTensorPair n (hessS u) (hessS v) =
      T - μ^2 - (∫ x, ⟪gradS u x,gradS v x⟫_ℝ ∂round n) ∧
    roundTensorPair n (normalChargeTensor ρ A G) (hessS v) =
      -T + μ^2 + mixedEnergy (weighted ρ) A v G := by
  let μ := ∫ x, G x ∂weighted ρ
  let f := fun x ↦ ρ x*G x
  have hInt : ∫ x, f x ∂round n = μ := (weighted_integral_eq_mul h G).symm
  have hVol := isotropic_round_stress hn
  have := hVol.1
  have hCf : Continuous f := h.1.continuous.mul hG.continuous
  let T := ∫ x, f x * f' x ∂round n
  have hMul : Integrable (fun x ↦ f x*f' x) (round n) := hVol.integrable (hCf.mul hF')
  have hi1 : Integrable (fun x ↦ μ * f x) (round n) := hVol.integrable (hCf.const_mul μ)
  have hi2 : Integrable (fun x ↦ μ * f' x) (round n) := hVol.integrable (hF'.const_mul μ)
  have hA : (∫ x, lapS u x * lapS v x ∂round n) = T - μ^2 := by
    calc
      _ = ∫ x, μ^2 - μ*f' x - μ*f x + f x*f' x ∂round n := by
        apply integral_congr_ae
        filter_upwards [round_support n] with x hx
        rw [hU x hx, hV x hx]
        change (μ-f x)*(μ-f' x) = _
        ring
      _ = _ := by
        have h₀ : Integrable (fun _ : Amb n ↦ μ^2) (round n) := integrable_const _
        have h₁ : Integrable (fun x ↦ μ^2-μ*f' x) (round n) := h₀.sub hi2
        have h₂ : Integrable (fun x ↦ μ^2-μ*f' x-μ*f x) (round n) := h₁.sub hi1
        rw [integral_add h₂ hMul,integral_sub h₁ hi1,integral_sub h₀ hi2,
          integral_const_mul, integral_const_mul, hInt, hMass, integral_const]
        have hv : (round n).real Set.univ = 1 := by simp [Measure.real]
        rw [hv, one_smul]
        change μ^2 - μ*μ - μ*μ + T = _
        ring
  have hB : (∫ x, ρ x*G x*lapS v x ∂round n) = -T + μ^2 := by
    calc
      _ = ∫ x, μ*f x-f x*f' x ∂round n := by
        apply integral_congr_ae
        filter_upwards [round_support n] with x hx
        rw [hV x hx]
        change f x*(μ-f' x) = _
        ring
      _ = _ := by
        rw [integral_sub hi1 hMul,integral_const_mul,hInt]
        change μ*μ-T = _
        ring
  exact ⟨by rw [roundTensorPair_hessian hn hu hv,hA],
    by rw [roundTensorPair_normalCharge_hessian hn h hG hv,hB]⟩

noncomputable def chargeAngularAt (hn : 0 < n) (t : NNReal) (ρ : Amb n → ℝ)
    (A : Amb n → End n) (G : Amb n → ℝ) : ℝ :=
  let f := fun x ↦ ρ x*G x
  let T := normalChargeTensor ρ A G
  (∫ x, f x * scalarRotationHeat hn t f x ∂round n) -
    roundTensorPair n T (tensorRotationHeat hn t T)

theorem scalarRotationHeat_zero_apply (hn : 0 < n) (f : Amb n → ℝ) (x : Amb n) :
    scalarRotationHeat hn 0 f x = f x := by
  simp [scalarRotationHeat,tensorHeatLaw_zero,integral_dirac]

theorem chargeAngularAt_zero (hn : 0 < n) (h : SmoothPair ρ A)
    {G : Amb n → ℝ} (hG : Continuous G) : chargeAngularAt hn 0 ρ A G = normalDefect ρ A G := by
  unfold chargeAngularAt normalDefect
  dsimp only
  rw [tensorRotationHeat_zero]
  simp only [scalarRotationHeat_zero_apply,roundTensorPair,normalChargeTensor,map_smul,
    real_inner_self_eq_norm_sq,norm_smul]
  have hF := h.1.continuous.mul hG
  let Q : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  have hQ : Continuous Q := LinearMap.continuous_of_finiteDimensional _
  have hd := (hQ.comp (continuous_complement h.2.1.continuous)).norm.pow 2
  have hVol := isotropic_round_stress hn
  have hd' : Continuous (fun x ↦ ‖(ρ x*G x)‖^2 * ‖tensorCoordinates (complement A x)‖^2) :=
    (hF.norm.pow 2).mul hd
  have hI₁ : Integrable (fun x ↦ ρ x*G x*(ρ x*G x)) (round n) := hVol.integrable (hF.mul hF)
  have hI₂ : Integrable (fun x ↦ (‖ρ x*G x‖*‖tensorCoordinates (complement A x)‖)^2) (round n) := by
    simpa only [mul_pow] using hVol.integrable hd'
  rw [← integral_sub hI₁ hI₂]
  apply integral_congr_ae
  exact ae_of_all _ fun _ ↦ by simp only [hsSq,mul_pow,Real.norm_eq_abs,sq_abs]; ring

noncomputable def chargeCorrectedPair (hn : 0 < n) (t : NNReal) (ρ : Amb n → ℝ)
    (A : Amb n → End n) (G u : Amb n → ℝ) : ℝ :=
  let Z := hessS u + normalChargeTensor ρ A G
  roundTensorPair n Z (tensorRotationHeat hn t Z)

/-- The integrated corrected tensor pairing before subtracting its value
at time zero. Every occurrence of heat is the actual round rotation heat. -/
theorem charge_corrected_pairing (hn : 0 < n) (h : SmoothPair ρ A)
    (t : NNReal) {u G : Amb n → ℝ} (hu : ContDiff ℝ ∞ u) (hG : ContDiff ℝ ∞ G)
    (hU : ∀ x, ‖x‖ = Real.sqrt n → lapS u x = (∫ y,G y ∂weighted ρ) - ρ x*G x) :
    let v := scalarRotationHeat hn t u
    chargeCorrectedPair hn t ρ A G u =
      -chargeAngularAt hn t ρ A G + (∫ x, G x ∂weighted ρ)^2 -
        (∫ x, ⟪gradS u x,gradS v x⟫_ℝ ∂round n) +
          2 * mixedEnergy (weighted ρ) A v G := by
  let v := scalarRotationHeat hn t u
  let f := fun x ↦ ρ x*G x
  let f' := scalarRotationHeat hn t f
  let H := hessS u
  let T := normalChargeTensor ρ A G
  have hv : ContDiff ℝ ∞ v := scalarRotationHeat_contDiff hn t hu
  have hf : ContDiff ℝ ∞ f := h.1.mul hG
  have hf' : ContDiff ℝ ∞ f' := scalarRotationHeat_contDiff hn t hf
  have hM : (∫ x, f' x ∂round n) = ∫ x, G x ∂weighted ρ :=
    (scalarRotationHeat_mean hn t hf.continuous).trans (weighted_integral_eq_mul h G).symm
  have hV : ∀ x, ‖x‖ = Real.sqrt n → lapS v x = (∫ y,G y ∂weighted ρ) - f' x :=
    fun _ hx ↦ scalarRotationHeat_solution_lap hn t hu hf.continuous hU hx
  have hPair := scalarCharge_pairings hn h hu hv hG hf'.continuous hM hU hV
  have hH : Continuous H := (contDiff_covD (contDiff_gradS hu)).continuous
  have hT : Continuous T := continuous_normalChargeTensor h hG.continuous
  have hQH : Continuous (tensorRotationHeat hn t H) := tensorRotationHeat_continuous hn t hH
  have hQT : Continuous (tensorRotationHeat hn t T) := tensorRotationHeat_continuous hn t hT
  have hHv : tensorRotationHeat hn t H = hessS v := (funext (hessS_rotationHeat hn t hu)).symm
  have hSym : roundTensorPair n H (tensorRotationHeat hn t T) =
      roundTensorPair n T (tensorRotationHeat hn t H) := by
    rw [roundTensorPair_comm H (tensorRotationHeat hn t T)]
    exact (roundTensorPair_heat_selfAdjoint hn t hT hH
      (fun _ hx ↦ hessS_symmetric hn hx hu)).symm
  have hExpand :
      chargeCorrectedPair hn t ρ A G u =
        roundTensorPair n H (hessS v) + 2 * roundTensorPair n T (hessS v) +
          roundTensorPair n T (tensorRotationHeat hn t T) := by
    unfold chargeCorrectedPair
    change roundTensorPair n (H+T) (tensorRotationHeat hn t (H+T)) = _
    rw [tensorRotationHeat_add_fields hn t hH hT,
      roundTensorPair_add_left hn hH hT (hQH.add hQT),
      roundTensorPair_add_right hn hH hQH hQT, roundTensorPair_add_right hn hT hQH hQT,hSym,hHv]
    ring
  rw [hExpand,hPair.1,hPair.2]
  unfold chargeAngularAt
  change (∫ x, f x*f' x ∂round n) - _ - _ + 2 * (- (∫ x, f x*f' x ∂round n) + _ + _) + _ = _
  ring

end YauGap.Geometry
