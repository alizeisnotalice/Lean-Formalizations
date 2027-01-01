module

public import Gap.Geometry.LocalTensorM18
public import Gap.Geometry.LocalCurlSummation
public import Gap.Geometry.LocalCurvatureSummation
public import Gap.Core.RankOne.Summed
public import Gap.Core.RankOne.Integrated

/-! # M.18 on the actual common level and fixed centralized sources -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Transfer
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

set_option maxHeartbeats 1000000 in
theorem local_tensor_m18 {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n)
      (V : MovingHeatLevel n) (ρ : Amb n → ℝ) (A : Amb n → End n) (pair : SmoothPair ρ A)
      (s T : ℝ), ∀ hs : 0 < s, 0 < T → T ≤ 1 → ∀ (h : ℝ) (hh : 0 < h), h ≤ 1 → 2*(1+h)*T ≤ V.limit →
      ∀ g : ℝ → Amb n → ℝ, ∀ hg : (∀ r, ContDiff ℝ ∞ (g r)),
      let τ := volume.restrict {r | Real.exp r ≤ T}
      let L r := h*Real.exp r
      let P r := normalChargeTensor ρ A (g r)
      let r₁ r := chargeGradientSource ρ A (g r)
      let r₂ r := tensorCurvatureSource (P r)
      let r₃ r := roundCurlRankThree (P r)
      let Y₁ r := localCurrentPrimitive hn (L r) (r₁ r)
      let Y₂ r := localCurvaturePrimitive hn (L r) (P r)
      let Y₃ r := localCurlPrimitive hn (L r) (P r)
      let Z r := localHeatCorrectedTensor hn pair (hg r) hs (mul_pos hh (Real.exp_pos r))
      Measurable (Function.uncurry r₁) →
      (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n → B₁ < |V.level (Real.exp r) x| →
        r₁ r x = 0 ∧ r₂ r x = 0 ∧ r₃ r x = 0) →
      ∀ N₁ N₂ N₃ : ℝ → ℝ,
      Integrable (fun r => (N₁ r)^2) τ → Integrable (fun r => (N₂ r)^2) τ →
      Integrable (fun r => (N₃ r)^2) τ →
      (∀ r, Real.exp r ≤ T →
        (0 ≤ N₁ r ∧ RankOne.DualBound (L r) (r₁ r) (N₁ r)) ∧
        (0 ≤ N₂ r ∧ TensorDualBound (L r) (r₂ r) (N₂ r)) ∧
        (0 ≤ N₃ r ∧ RankThreeDualBound (L r) (r₃ r) (N₃ r))) →
      AEStronglyMeasurable (fun r => ∫ x, hsSq (Z r x) ∂round n) τ →
      AEStronglyMeasurable (fun r => (tensorRoundH1 (L r) (Y₂ r))^2) τ →
      StronglyMeasurable (Function.uncurry (fun r => tensorScaledCutJet 1 (fun _ => 1) (Y₂ r))) →
      AEStronglyMeasurable (fun r => ∫ x, hsSq (Y₂ r x) ∂round n) τ →
      AEStronglyMeasurable (fun r => (rankThreeRoundH1 (L r) (Y₃ r))^2) τ →
      StronglyMeasurable (Function.uncurry (fun r => rankThreeFullJet (Y₃ r))) →
      AEStronglyMeasurable (fun r => (∫ x, ‖Y₃ r x‖^2 ∂round n) +
        (∫ x, rankThreeLieEnergy (Y₃ r) x ∂round n)) τ →
      ∃ Zsum : Lp (TensorCoordinates n) 2 (round n),
        (∫ r, ∫ x, hsSq (Z r x) ∂round n ∂τ) + ‖Zsum‖^2 ≤
          C*((∫ r, (N₁ r)^2 ∂τ) + (∫ r, (N₂ r)^2 ∂τ) + ∫ r, (N₃ r)^2 ∂τ) ∧
        ∀ W : SmoothSymTangentTensorFields n,
          ⟪Zsum,smoothSymTangentToLp W⟫_ℝ = ∫ r, roundTensorPair n (Z r) W.val ∂τ := by
  obtain ⟨C₁,hC₁,hsum₁⟩ := RankOne.summed_covD hB₁
  obtain ⟨C₂,hC₂,hsum₂⟩ := actual_local_curvature_summation hB₁
  obtain ⟨C₃,hC₃,hsum₃⟩ := actual_local_curl_summation hB₁
  let C₀ := 36+C₁^2+C₂^2+C₃^2
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  refine ⟨17*C₀,by positivity,?_⟩
  intro n hn V ρ A pair s T hs hT hT₁ h hh hh₁ hLim g hg τ L P r₁ r₂ r₃ Y₁ Y₂ Y₃ Z
    hm hSup N₁ N₂ N₃ hN₁ hN₂ hN₃ hD hZm hY₂m hY₂j hY₂em hY₃m hY₃j hY₃em
  let E₁ := ∫ r, (N₁ r)^2 ∂τ
  let E₂ := ∫ r, (N₂ r)^2 ∂τ
  let E₃ := ∫ r, (N₃ r)^2 ∂τ
  let E₀ := E₁+E₂+E₃
  let B := C₀*E₀
  have hE₁ : 0 ≤ E₁ := integral_nonneg fun _ => sq_nonneg _
  have hE₂ : 0 ≤ E₂ := integral_nonneg fun _ => sq_nonneg _
  have hE₃ : 0 ≤ E₃ := integral_nonneg fun _ => sq_nonneg _
  have hE₀ : 0 ≤ E₀ := by unfold E₀; positivity
  have hB : 0 ≤ B := mul_nonneg hC₀.le hE₀
  have hP (r : ℝ) := normalChargeTensor_smooth pair (hg r)
  have hr₁ (r : ℝ) : ContDiff ℝ ∞ (r₁ r) := chargeCurrent_smooth pair (hg r)
  have hr₁t (r : ℝ) : RankOne.Tangent (r₁ r) := fun _ hx => chargeGradientSource_tangent pair (g r) hx
  have h₁ := hsum₁ n hn V T hT hT₁ h hh hh₁ hLim r₁ hr₁ hr₁t hm
    (fun r hr x hx hOut => (hSup r hr x hx hOut).1) N₁ hN₁ (fun r hr => (hD r hr).1)
  have h₂ := hsum₂ n hn V T hT hT₁ h hh hh₁ hLim P hP
    (fun r hr x hx hOut => (hSup r hr x hx hOut).2.1) N₂ hN₂ (fun r hr => (hD r hr).2.1) hY₂m hY₂j hY₂em
  have h₃ := hsum₃ n hn V T hT hT₁ h hh hh₁ hLim P hP
    (fun r hr x hx hOut => (hSup r hr x hx hOut).2.2) N₃ hN₃ (fun r hr => (hD r hr).2.2) hY₃m hY₃j hY₃em
  have h₁E := RankOne.summed_H1 hn hh hr₁ hr₁t hm hN₁ (fun r hr => (hD r hr).1)
  have hL (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos _)
  have hY₁ (r : ℝ) : ContDiff ℝ ∞ (Y₁ r) := localCurrentPrimitive_smooth hn (hL r).le (hr₁ r)
  have hY₁t (r : ℝ) : RankOne.Tangent (Y₁ r) :=
    localCurrentPrimitive_tangent hn (L r) (hr₁ r) (hr₁t r)
  have hYm : Measurable (Function.uncurry Y₁) :=
    RankOne.primitive_measurable hn (measurable_const.mul Real.measurable_exp) (fun r => (hL r).le) hm
  have hCovm : Measurable (Function.uncurry fun r => RankOne.derivative (Y₁ r)) :=
    RankOne.derivative_measurable hYm hY₁
  let e₁ r := ∫ x, hsSq (covD (Y₁ r) x) ∂round n
  let e₂ r := ∫ x, hsSq (Y₂ r x) ∂round n
  let e₃ r := (∫ x, ‖Y₃ r x‖^2 ∂round n) + (∫ x, rankThreeLieEnergy (Y₃ r) x ∂round n)
  have he₁m : AEStronglyMeasurable e₁ τ := by
    change AEStronglyMeasurable (fun r => ∫ x, ‖RankOne.derivative (Y₁ r) x‖^2 ∂round n) τ
    have hMeas : StronglyMeasurable
        (fun p : ℝ × Amb n => ‖RankOne.derivative (Y₁ p.1) p.2‖^2) :=
      ((hCovm.norm.pow_const (2 : ℕ)).stronglyMeasurable)
    exact hMeas.integral_prod_right'.aestronglyMeasurable
  have he₁ : Integrable e₁ τ := (hN₁.const_mul 36).mono' he₁m
    (h₁E.2.2.mono fun r hr => by
      have hq : 0 ≤ e₁ r := integral_nonneg fun _ => sq_nonneg _
      rw [Real.norm_of_nonneg hq]
      exact hr)
  have hi₁ : (∫ r,e₁ r ∂τ) ≤ 36*E₁ :=
    (integral_mono_ae he₁ (hN₁.const_mul 36) h₁E.2.2).trans_eq (integral_const_mul _ _)
  have hi₂ : (∫ r,e₂ r ∂τ) ≤ 9*E₂ := h₂.2.1
  have hi₃ : (∫ r,e₃ r ∂τ) ≤ 9*E₃ := h₃.2.1
  have hsourceI : Integrable (fun r => localSourceEnergy (Y₃ r) (Y₁ r) (Y₂ r)) τ := by
    have hi := (h₃.1.add he₁).add h₂.1
    change Integrable (fun r => e₃ r+e₁ r+e₂ r) τ
    exact hi
  have hsource : (∫ r,localSourceEnergy (Y₃ r) (Y₁ r) (Y₂ r) ∂τ) ≤ B := by
    change (∫ r,e₃ r+e₁ r+e₂ r ∂τ) ≤ B
    have he₃ : Integrable e₃ τ := h₃.1
    have he₂ : Integrable e₂ τ := h₂.1
    have hE : (∫ r,e₃ r+e₁ r+e₂ r ∂τ) =
        (∫ r,e₃ r ∂τ)+(∫ r,e₁ r ∂τ)+(∫ r,e₂ r ∂τ) := by
      have h31 : Integrable (fun r => e₃ r+e₁ r) τ := he₃.add he₁
      have hEq := integral_add h31 he₂
      rw [integral_add he₃ he₁] at hEq
      exact hEq
    rw [hE]
    have hCe : 36 ≤ C₀ := by unfold C₀; linarith only [sq_nonneg C₁,sq_nonneg C₂,sq_nonneg C₃]
    have h1 := mul_le_mul_of_nonneg_right hCe hE₁
    have h2 := mul_le_mul_of_nonneg_right hCe hE₂
    have h3 := mul_le_mul_of_nonneg_right hCe hE₃
    unfold B E₀
    rw [mul_add,mul_add]
    linarith only [hi₁,hi₂,hi₃,h1,h2,h3,hE₂,hE₃]
  have hsqrt (c E : ℝ) (hc : 0 ≤ c) (hE : 0 ≤ E) (hc' : c^2 ≤ C₀) (hE' : E ≤ E₀) :
      c*Real.sqrt E ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq hc,← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt (mul_le_mul hc' hE' hE hC₀.le)
  have hB₁ : C₁*Real.sqrt E₁ ≤ Real.sqrt B := hsqrt C₁ E₁ hC₁.le hE₁
    (by unfold C₀; linarith only [sq_nonneg C₁,sq_nonneg C₂,sq_nonneg C₃]) (by unfold E₀; linarith only [hE₂,hE₃])
  have hB₂ : C₂*Real.sqrt E₂ ≤ Real.sqrt B := hsqrt C₂ E₂ hC₂.le hE₂
    (by unfold C₀; linarith only [sq_nonneg C₁,sq_nonneg C₂,sq_nonneg C₃]) (by unfold E₀; linarith only [hE₁,hE₃])
  have hB₃ : C₃*Real.sqrt E₃ ≤ Real.sqrt B := hsqrt C₃ E₃ hC₃.le hE₃
    (by unfold C₀; linarith only [sq_nonneg C₁,sq_nonneg C₂,sq_nonneg C₃]) (by unfold E₀; linarith only [hE₁,hE₂])
  have hWeak₁ (W : SmoothSymTangentTensorFields n) :
      Integrable (fun r => roundVectorPair n (Y₁ r) (divTensor W.val)) τ ∧
      |∫ r, roundVectorPair n (Y₁ r) (divTensor W.val) ∂τ| ≤
        Real.sqrt B*Real.sqrt (∫ x, hsSq (W.val x) ∂round n) := by
    obtain ⟨hW,hWT,hWS⟩ := smoothSymTangent W
    let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    have hJ : Continuous (fun x => J (W.val x)) := J.continuous.comp hW.continuous
    have hI : Integrable (fun x => ‖J (W.val x)‖^2) (round n) :=
      round_integrable_of_continuous (hJ.norm.pow 2)
    have h := h₁ (fun x => J (W.val x)) hJ.stronglyMeasurable hI
    have hEq (r : ℝ) :
        (∫ x, ⟪RankOne.derivative (Y₁ r) x,J (W.val x)⟫_ℝ ∂round n) =
          -roundVectorPair n (Y₁ r) (divTensor W.val) := by
      have hG := divTensor_green hn hW (hY₁ r) (hY₁t r) (fun x hx => (hWT x hx).2)
        (fun x hx => (hWT x hx).1)
        (fun x hx u v => (real_inner_comm _ _).trans (hWS x hx v u))
      change (∫ x, ⟪J (covD (Y₁ r) x),J (W.val x)⟫_ℝ ∂round n) = _
      have h₁p (x : Amb n) : ⟪J (covD (Y₁ r) x),J (W.val x)⟫_ℝ =
          ⟪tensorCoordinates (W.val x),tensorCoordinates (covD (Y₁ r) x)⟫_ℝ :=
        real_inner_comm _ _
      rw [roundVectorPair_comm (Y₁ r) (divTensor W.val)]
      simpa only [h₁p,roundVectorPair] using hG
    change Integrable (fun r => ∫ x, ⟪RankOne.derivative (Y₁ r) x,J (W.val x)⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x, ⟪RankOne.derivative (Y₁ r) x,J (W.val x)⟫_ℝ ∂round n ∂τ| ≤
        C₁*Real.sqrt E₁*Real.sqrt (∫ x,hsSq (W.val x) ∂round n) at h
    simp_rw [hEq,integral_neg,abs_neg] at h
    have hi : Integrable (fun r => -(-roundVectorPair n (Y₁ r) (divTensor W.val))) τ := h.1.neg
    exact ⟨(by simpa only [neg_neg] using hi), h.2.trans (mul_le_mul_of_nonneg_right hB₁ (Real.sqrt_nonneg _))⟩
  have hWeak₂ (W : SmoothSymTangentTensorFields n) :
      Integrable (fun r => roundTensorPair n (Y₂ r) W.val) τ ∧
      |∫ r, roundTensorPair n (Y₂ r) W.val ∂τ| ≤
        Real.sqrt B*Real.sqrt (∫ x, hsSq (W.val x) ∂round n) := by
    have h := h₂.2.2 W.val (smoothSymTangent W).1.continuous
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hB₂ (Real.sqrt_nonneg _))⟩
  have hWeak₃ (J : Amb n → RankThreeValueJet n) (hJ : StronglyMeasurable J)
      (hJI : Integrable (fun x => ‖J x‖^2) (round n)) :
      Integrable (fun r => ∫ x, ⟪rankThreeFullJet (Y₃ r) x,J x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x, ⟪rankThreeFullJet (Y₃ r) x,J x⟫_ℝ ∂round n ∂τ| ≤
        Real.sqrt B*Real.sqrt (∫ x,‖J x‖^2 ∂round n) := by
    have h := h₃.2.2 J hJ hJI
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hB₃ (Real.sqrt_nonneg _))⟩
  obtain ⟨Zsum,hZsum,hZpair⟩ := local_tensor_mass_m18_of_source_costs hn pair hg hs
    hL hB hZm hsourceI hsource hWeak₃ hWeak₁ hWeak₂
  refine ⟨Zsum,?_,hZpair⟩
  change (∫ r,∫ x,hsSq (Z r x) ∂round n ∂τ)+‖Zsum‖^2 ≤ (17*C₀)*E₀
  exact hZsum.trans_eq (by unfold B; ring)

end YauGap.Geometry
