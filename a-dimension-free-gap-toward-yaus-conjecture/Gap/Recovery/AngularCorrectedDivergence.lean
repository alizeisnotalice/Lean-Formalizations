module

public import Gap.Recovery.VectorPrimitiveDual
public import Gap.Recovery.PositiveChargeDual
public import Gap.Recovery.RoundTwoStress
public import Gap.Geometry.TensorHeatDivergence
public import Gap.Geometry.PointwiseRoundBochner

/-! # The divergence source of the physical corrected charge in (M:38) -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Interval

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def angularChargeCorrected (ρ : Amb n → ℝ) (A : Amb n → End n) (G u : Amb n → ℝ) :
    Amb n → End n := hessS u + roundChargeTensor ρ A G

theorem angularChargeCorrected_contDiff (h : SmoothPair ρ A)
    {G u : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (angularChargeCorrected ρ A G u) :=
  (contDiff_covD (contDiff_gradS hu)).add ((h.1.mul hG).smul (contDiff_proj.sub h.2.1))

theorem angularChargeCorrected_div (hn : 0 < n) (h : SmoothPair ρ A)
    {G u : Amb n → ℝ} (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u)
    (hP : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → -lapS u x = ρ x*G x - ∫ y,G y ∂weighted ρ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    divTensor (angularChargeCorrected ρ A G u) x = gradS u x - ρ x • A x (gradS G x) := by
  let f := fun y => ρ y*G y
  have hf : ContDiff ℝ ∞ f := h.1.mul hG
  have hH : ContDiff ℝ ∞ (hessS u) := contDiff_covD (contDiff_gradS hu)
  let S := fun y => f y • proj y
  let U := fun y => f y • A y
  have hS : ContDiff ℝ ∞ S := hf.smul contDiff_proj
  have hU : ContDiff ℝ ∞ U := hf.smul h.2.1
  have hEq : angularChargeCorrected ρ A G u = fun y => (1 : ℝ) • hessS u y + (1 : ℝ) • (S y-U y) := by
    funext y
    simp only [angularChargeCorrected,roundChargeTensor,complement,Pi.add_apply,one_smul]
    rw [smul_sub]
  have he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      lapS u y = (∫ z,G z ∂weighted ρ) - f y := fun y hy => by
    have hh := hP y hy
    dsimp only [f]
    linarith only [hh]
  have hGrad := gradS_eqOn_round hn (contDiff_lapS hu) (contDiff_const.sub hf) he hx
  have hg : gradS (fun y => (∫ z,G z ∂weighted ρ) - f y) x = -gradS f x := by
    unfold gradS gradient
    rw [fderiv_fun_sub (differentiableAt_const _) (hf.differentiable (by simp) x)]
    simp only [fderiv_fun_const,zero_sub,map_neg]
  rw [hEq,divTensor_add_smul hH (hS.sub hU),one_smul,one_smul,divTensor_sub_smooth hS hU,
    divTensor_hessS hn hu hx,divTensor_scalar_metric hn hf hx,round_div_weighted_chargeStress hn h hG hx,
    hGrad,hg]
  abel

/-- The time-integrated true divergence term of the corrected charge is
controlled by its localized stress source and the positive scalar majorant. -/
theorem angularChargeCorrected_div_heat_dual (hn : 2 ≤ n) (h : SmoothPair ρ A)
    {V G u : Amb n → ℝ} (hV : Continuous V) (hG : ContDiff ℝ ∞ G) (hu : ContDiff ℝ ∞ u)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → 0 ≤ V x)
    {C l B s E : ℝ} (hC : 0 ≤ C) (hl : 0 < l) (hl₁ : l ≤ 1) (hB : 0 ≤ B)
    (hs : 0 < s) (hsl : s ≤ l) (hE : 0 ≤ E)
    (hDom : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → |G x| ≤ C*V x)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ B)
    (hPoisson : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      -lapS u x = ρ x*G x-(∫ y, G y ∂weighted ρ))
    (hDual : ∀ W : Amb n → Amb n, ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) →
      (roundVectorPair n (fun x => ρ x • A x (gradS G x)) W)^2 ≤
        E*(∫ x,l⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n)) :
    (∫ r in 0..s,∫ x,‖divTensor (tensorRotationHeat (by omega : 0 < n)
      (Real.toNNReal r) (angularChargeCorrected ρ A G u)) x‖^2 ∂round n) ≤
      3*(E+(3*C^2*(∫ x,V x ∂weighted ρ)*B)/(1-Real.exp (-1))) := by
  have hn₀ : 0 < n := by omega
  let Z := angularChargeCorrected ρ A G u
  let R := fun x => ρ x • A x (gradS G x)
  let D := (3*C^2*(∫ x,V x ∂weighted ρ)*B)/(1-Real.exp (-1))
  have hZ : ContDiff ℝ ∞ Z := angularChargeCorrected_contDiff h hG hu
  have hR : ContDiff ℝ ∞ R := h.1.smul (h.2.1.clm_apply (contDiff_gradS hG))
  have hD : 0 ≤ D := by
    have hm : 0 ≤ ∫ x,V x ∂weighted ρ := integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos)
    have hden : 0 ≤ 1-Real.exp (-1) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
    dsimp only [D]
    positivity
  have hNew (W : Amb n → Amb n) (hW : ContDiff ℝ ∞ W)
      (hWtan : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ⟪W x,x⟫_ℝ = 0) :
      (roundVectorPair n (divTensor Z) W)^2 ≤
        2*(E+D)*(∫ x,s⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n) := by
    let X := ∫ x,l⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n
    let Y := ∫ x,s⁻¹*‖W x‖^2+hsSq (covD W x) ∂round n
    have hVol := isotropic_round_stress hn₀
    have hInt₁ : Integrable (fun x => ⟪gradS u x,W x⟫_ℝ) (round n) :=
      hVol.integrable ((contDiff_gradS hu).continuous.inner hW.continuous)
    have hInt₂ : Integrable (fun x => ⟪R x,W x⟫_ℝ) (round n) :=
      hVol.integrable (hR.continuous.inner hW.continuous)
    have hPair : roundVectorPair n (divTensor Z) W =
        roundVectorPair n (gradS u) W - roundVectorPair n R W := by
      unfold roundVectorPair
      rw [← integral_sub hInt₁ hInt₂]
      apply integral_congr_ae
      filter_upwards [round_support n] with x hx
      rw [angularChargeCorrected_div hn₀ h hG hu hPoisson hx,inner_sub_left]
    have hK : Continuous (fun x => hsSq (covD W x)) :=
      continuous_hsSq.comp (contDiff_covD hW).continuous
    have hXY : X ≤ Y := by
      have hi (q : ℝ) : Integrable (fun x => q⁻¹*‖W x‖^2+hsSq (covD W x)) (round n) :=
        hVol.integrable (((hW.continuous.norm.pow 2).const_mul _).add hK)
      apply integral_mono (hi l) (hi s)
      intro x
      exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ hs hsl) (sq_nonneg (‖W x‖))) le_rfl
    have hRdual : (roundVectorPair n R W)^2 ≤ E*X := hDual W hW hWtan
    have hUdual : (roundVectorPair n (gradS u) W)^2 ≤ D*X :=
      round_charge_gradient_dual_of_positive_heat hn h hV hG.continuous hu hVpos hC hl hl₁ hB hDom hFirst hPoisson hW hWtan
    rw [hPair]
    refine (show (roundVectorPair n (gradS u) W-roundVectorPair n R W)^2 ≤
      2*((roundVectorPair n (gradS u) W)^2+(roundVectorPair n R W)^2) by
        nlinarith only [sq_nonneg (roundVectorPair n (gradS u) W+roundVectorPair n R W)]).trans ?_
    calc
      _ ≤ 2*(D*X+E*X) := mul_le_mul_of_nonneg_left (add_le_add hUdual hRdual) (by norm_num)
      _ = 2*(E+D)*X := by ring
      _ ≤ 2*(E+D)*Y := mul_le_mul_of_nonneg_left hXY (by positivity)
  have h := actual_vector_integrated_heat_dual hn₀ hs (show 0 ≤ 2*(E+D) by positivity)
    (contDiff_divTensor hZ) (fun _ hx => divTensor_tangent hn₀ Z hx) hNew
  have he (r : ℝ) :
      (fun x => divTensor (tensorRotationHeat hn₀ (Real.toNNReal r) Z) x) =
        vectorRotationHeat hn₀ (Real.toNNReal r) (divTensor Z) :=
    funext (divTensor_rotationHeat hn₀ _ hZ)
  change (∫ r in 0..s,∫ x,‖divTensor (tensorRotationHeat hn₀ (Real.toNNReal r) Z) x‖^2 ∂round n) ≤
    3*(E+D)
  simp only [show ∀ r x, divTensor (tensorRotationHeat hn₀ (Real.toNNReal r) Z) x =
    vectorRotationHeat hn₀ (Real.toNNReal r) (divTensor Z) x from fun r x => congrFun (he r) x]
  exact h.trans_eq (by ring)

end YauGap.Recovery
