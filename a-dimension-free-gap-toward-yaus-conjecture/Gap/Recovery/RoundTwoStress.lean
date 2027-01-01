module

public import Gap.Recovery.RoundStressProduct

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Geometry InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

theorem trace_round_rankOne (a b : Amb n) :
    LinearMap.trace ℝ (Amb n) ((innerSL ℝ a).smulRight b).toLinearMap = ⟪a,b⟫_ℝ := by
  exact LinearMap.trace_smulRight _ _

theorem pair_round_rankOne (a b : Amb n) (T : End n)
    (hT : ∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) :
    ⟪tensorCoordinates ((innerSL ℝ a).smulRight b), tensorCoordinates T⟫_ℝ = ⟪a, T b⟫_ℝ := by
  rw [tensor_inner_eq_trace _ _ hT]
  have hR : T.comp ((innerSL ℝ a).smulRight b) = (innerSL ℝ a).smulRight (T b) := by
    ext1 u
    exact map_smul T _ b
  rw [hR, trace_round_rankOne]

theorem divS_skew_gradient_pair (hn : 0 < n) {F L : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divS (fun y => F y • gradS L y - L y • gradS F y) x =
      F x * lapS L x - L x * lapS F x := by
  let G := gradS F
  let H := gradS L
  have hG : ContDiff ℝ ∞ G := contDiff_gradS hF
  have hH : ContDiff ℝ ∞ H := contDiff_gradS hL
  have hGT : ⟪G x, x⟫_ℝ = 0 := proj_tangent hn hx _
  have hHT : ⟪H x, x⟫_ℝ = 0 := proj_tangent hn hx _
  rw [divS, covD_sub_smooth (Y := fun y => F y • gradS L y) (V := fun y => L y • gradS F y) (hF.smul hH) (hL.smul hG),
    covD_scalar_mul_tangent hF hH hHT, covD_scalar_mul_tangent hL hG hGT]
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_sub, map_add, map_smul, smul_eq_mul,
    trace_round_rankOne]
  change (F x * lapS L x + ⟪G x, H x⟫_ℝ) - (L x * lapS F x + ⟪H x, G x⟫_ℝ) = _
  rw [real_inner_comm (G x) (H x)]
  ring

theorem round_skew_gradient_pair_contraction (hn : 0 < n) {F L : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L) (s : ℝ) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) (C B Z : End n) (hZ : ∀ u v, ⟪Z u, v⟫_ℝ = ⟪u, Z v⟫_ℝ) :
    ⟪tensorCoordinates (s • covD (fun y => F y • gradS L y - L y • gradS F y) x +
      (F x • C - L x • B)), tensorCoordinates Z⟫_ℝ =
    ⟪tensorCoordinates (F x • (s • hessS L x + C) - L x • (s • hessS F x + B)),
      tensorCoordinates Z⟫_ℝ := by
  let G := gradS F
  let H := gradS L
  have hG : ContDiff ℝ ∞ G := contDiff_gradS hF
  have hH : ContDiff ℝ ∞ H := contDiff_gradS hL
  have hGT : ⟪G x, x⟫_ℝ = 0 := proj_tangent hn hx _
  have hHT : ⟪H x, x⟫_ℝ = 0 := proj_tangent hn hx _
  rw [covD_sub_smooth (Y := fun y => F y • gradS L y) (V := fun y => L y • gradS F y) (hF.smul hH) (hL.smul hG),
    covD_scalar_mul_tangent hF hH hHT, covD_scalar_mul_tangent hL hG hGT]
  change ⟪tensorCoordinates (s • ((F x • hessS L x + (innerSL ℝ (G x)).smulRight (H x)) -
      (L x • hessS F x + (innerSL ℝ (H x)).smulRight (G x))) +
      (F x • C - L x • B)), tensorCoordinates Z⟫_ℝ = _
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, real_inner_smul_left,
    pair_round_rankOne _ _ Z hZ]
  rw [← hZ (H x) (G x), real_inner_comm (G x) (Z (H x))]
  ring

def roundChargeTensor (ρ : Amb n → ℝ) (A : Amb n → End n) (b : Amb n → ℝ)
    (x : Amb n) : End n := (ρ x * b x) • complement A x

def twoStressR (ρ : Amb n → ℝ) (A U : Amb n → End n) (w p : Amb n → ℝ)
    (x : Amb n) : End n := (ρ x * w x) • A x - (p x • proj x - U x)

theorem round_div_weighted_chargeStress {ρ b : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (h : SmoothPair ρ A) (hb : ContDiff ℝ ∞ b) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    divTensor (fun y => (ρ y * b y) • A y) x = ρ x • A x (gradS b x) := by
  have he : (fun y => (ρ y * b y) • A y) = fun y => b y • (ρ y • A y) := by
    funext y
    rw [smul_smul, mul_comm]
  rw [he, divTensor_scalar_mul hb ((smoothPair_roundTensor h).smul h.1) hx,
    round_stationaryTensor_div hn h hx, smul_zero, zero_add]
  rfl

theorem correctedTensor_symmetric_for_twoStress (hn : 0 < n) {ρ b F : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hF : ContDiff ℝ ∞ F)
    (s : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    ∀ u v, ⟪correctedTensor ρ A s F b x u,v⟫_ℝ =
      ⟪u,correctedTensor ρ A s F b x v⟫_ℝ := by
  intro u v
  change ⟪s • hessS F x u + (ρ x * b x) • complement A x u,v⟫_ℝ =
    ⟪u,s • hessS F x v + (ρ x * b x) • complement A x v⟫_ℝ
  rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, hessS_symmetric hn hx hF,
    complement_symmetric (h.2.2.2 x hx).2.1]

/-- Complement of the charge tensor reduces to the weighted original stress. -/
theorem round_chargeTensor_metric_sub (ρ w : Amb n → ℝ) (A : Amb n → End n) :
    (fun x => (ρ x * w x) • proj x - roundChargeTensor ρ A w x) =
      fun x => (ρ x * w x) • A x := by
  funext x
  unfold roundChargeTensor complement
  rw [smul_sub]
  module

set_option maxHeartbeats 800000 in
/-- Two-stress identity on the physical sphere, in the volume-density form
of (M.3). A smooth tangent symmetric transported stress gives the
symmetric tensor `U` and its scalar trace `p`. -/
theorem round_twoStress_volume (hn : 0 < n) (s : ℝ) (hs : 0 < s)
    {ρ F L b w p : Amb n → ℝ} {A U : Amb n → End n}
    (h : SmoothPair ρ A) (hU : IsRoundSymmetricTensor U)
    (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L) (hb : ContDiff ℝ ∞ b)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (_hTraceU : ∀ x, ‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (U x).toLinearMap = p x)
    (hFcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS F x)
    (hLcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * w x - p x = -s * lapS L x) :
    let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
    let C : Amb n → End n := fun x => roundChargeTensor ρ A w x - U x
    let R := twoStressR ρ A U w p
    let Z := correctedTensor ρ A s F b
    let Zo : Amb n → End n := fun x => s • hessS L x + C x
    let Y : Amb n → Amb n := fun x => F x • gradS L x - L x • gradS F x
    0 = -s⁻¹ * (∫ x, ⟪J (F x • Zo x - L x • Z x), J (Z x)⟫_ℝ ∂round n)
      - s⁻¹ * (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) *
          (1 - hsSq (complement A x)) ∂round n)
      + s⁻¹ * (∫ x, F x * ρ x * b x * (p x - ⟪J (complement A x), J (U x)⟫_ℝ) ∂round n)
      - s * (∫ x, ⟪gradS F x, Y x⟫_ℝ ∂round n)
      + (∫ x, F x * ⟪divTensor R x, gradS F x⟫_ℝ +
          ⟪R x (gradS F x), gradS F x⟫_ℝ ∂round n)
      + ∫ x, ρ x * (⟪A x (F x • gradS b x - b x • gradS F x), gradS L x⟫_ℝ -
          2 * L x * ⟪A x (gradS b x), gradS F x⟫_ℝ) ∂round n := by
  let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
  let B := complement A
  let P := roundChargeTensor ρ A b
  let W := roundChargeTensor ρ A w
  let C : Amb n → End n := fun x => W x - U x
  let R := twoStressR ρ A U w p
  let Z := correctedTensor ρ A s F b
  let Zo : Amb n → End n := fun x => s • hessS L x + C x
  let G := gradS F
  let H := gradS L
  let Y : Amb n → Amb n := fun x => F x • H x - L x • G x
  let T : Amb n → End n := fun x => F x • C x - L x • P x
  let S : Amb n → End n := fun x => (ρ x * b x) • A x
  let q : Amb n → ℝ := fun x => F x * (ρ x * w x - p x) - L x * (ρ x * b x)
  let r : Amb n → ℝ := fun x => ρ x * b x
  have hG : ContDiff ℝ ∞ G := contDiff_gradS hF
  have hH : ContDiff ℝ ∞ H := contDiff_gradS hL
  have hY : ContDiff ℝ ∞ Y := (hF.smul hH).sub (hL.smul hG)
  have hYTan (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ⟪Y x, x⟫_ℝ = 0 := by
    change ⟪F x • H x - L x • G x, x⟫_ℝ = 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪H x,x⟫_ℝ = 0 from proj_tangent hn hx _, show ⟪G x,x⟫_ℝ = 0 from proj_tangent hn hx _,
      mul_zero, mul_zero, sub_zero]
  have hBs := smoothPair_roundComplement hn h
  have hAs := smoothPair_roundTensor h
  have hP : IsRoundSymmetricTensor P := hBs.smul (h.1.mul hb)
  have hW : IsRoundSymmetricTensor W := hBs.smul (h.1.mul hw)
  have hC : IsRoundSymmetricTensor C := hW.sub hU
  have hT : IsRoundSymmetricTensor T := (hC.smul hF).sub (hP.smul hL)
  have hS : IsRoundSymmetricTensor S := hAs.smul (h.1.mul hb)
  have hR : IsRoundSymmetricTensor R :=
    (hAs.smul (h.1.mul hw)).sub (hU.scalarMetric_sub hn hp)
  have hq : ContDiff ℝ ∞ q := (hF.mul ((h.1.mul hw).sub hp)).sub (hL.mul (h.1.mul hb))
  have hr : ContDiff ℝ ∞ r := h.1.mul hb
  have hqEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : q x = -s * divS Y x := by
    dsimp only [q, Y, G, H]
    rw [hLcharge x hx, hFcharge x hx, divS_skew_gradient_pair hn hF hL hx]
    ring
  have hStart := round_skew_polarized_exact hn s hs.ne' hY hF hq hr hYTan hT hP hqEq hFcharge
  have hPair :
      (∫ x, ⟪J (s • covD Y x + T x), J (Z x)⟫_ℝ ∂round n) =
      ∫ x, ⟪J (F x • Zo x - L x • Z x), J (Z x)⟫_ℝ ∂round n := by
    apply integral_congr_ae
    exact (round_support n).mono fun x hx =>
      round_skew_gradient_pair_contraction hn hF hL s hx (C x) (P x) (Z x)
        (correctedTensor_symmetric_for_twoStress hn h hF s hx)
  have hIdS : (fun x => r x • proj x - P x) = S := round_chargeTensor_metric_sub ρ b A
  have hIdT : (fun x => q x • proj x - T x) = fun x => F x • R x - L x • S x := by
    funext x
    simp only [q, T, R, S, C, W, P, roundChargeTensor, twoStressR, complement,
      smul_sub, smul_smul]
    module
  have hJ := J.continuous_of_finiteDimensional
  have hTrace :
      (∫ x, q x * r x - ⟪J (T x), J (P x)⟫_ℝ ∂round n) =
      (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) * (1 - hsSq (B x)) ∂round n) -
      ∫ x, F x * ρ x * b x * (p x - ⟪J (B x), J (U x)⟫_ℝ) ∂round n := by
    have hsSqC : Continuous (fun x => hsSq (B x)) := (hJ.comp hBs.smooth.continuous).norm.pow 2
    have hDef : Integrable (fun x => ρ x ^ 2 * b x * (F x * w x - L x * b x) *
        (1 - hsSq (B x))) (round n) := round_integrable_of_continuous
      ((((h.1.continuous.pow 2).mul hb.continuous).mul
        ((hF.continuous.mul hw.continuous).sub (hL.continuous.mul hb.continuous))).mul
        (continuous_const.sub hsSqC))
    have hTr : Integrable (fun x => F x * ρ x * b x * (p x - ⟪J (B x), J (U x)⟫_ℝ))
        (round n) := round_integrable_of_continuous
      (((hF.continuous.mul h.1.continuous).mul hb.continuous).mul
        (hp.continuous.sub ((hJ.comp hBs.smooth.continuous).inner (hJ.comp hU.smooth.continuous))))
    rw [← integral_sub hDef hTr]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change q x * r x - ⟪J (T x), J (P x)⟫_ℝ =
      ρ x ^ 2 * b x * (F x * w x - L x * b x) * (1 - hsSq (B x)) -
        F x * ρ x * b x * (p x - ⟪J (B x), J (U x)⟫_ℝ)
    simp only [q, r, T, C, P, W, roundChargeTensor, B, map_sub, map_smul,
      inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (J (complement A x)) (J (U x))]
    rw [real_inner_self_eq_norm_sq]
    unfold hsSq
    ring
  have hDivEq (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      divTensor (fun y => F y • R y - L y • S y) x =
        F x • divTensor R x + R x (G x) -
          (L x • (ρ x • A x (gradS b x)) + (ρ x * b x) • A x (H x)) := by
    rw [divTensor_sub_smooth (S := fun y => F y • R y) (T := fun y => L y • S y)
      (hF.smul hR.smooth) (hL.smul hS.smooth),
      divTensor_scalar_mul hF hR hx, divTensor_scalar_mul hL hS hx,
      round_div_weighted_chargeStress hn h hb hx]
    rfl
  have hPairDiv :
      (∫ x, ⟪divTensor (fun y => F y • R y - L y • S y) x, G x⟫_ℝ ∂round n) +
      (∫ x, ⟪divTensor S x, Y x⟫_ℝ ∂round n) =
      (∫ x, F x * ⟪divTensor R x, G x⟫_ℝ + ⟪R x (G x), G x⟫_ℝ ∂round n) +
      ∫ x, ρ x * (⟪A x (F x • gradS b x - b x • G x), H x⟫_ℝ -
          2 * L x * ⟪A x (gradS b x), G x⟫_ℝ) ∂round n := by
    have hDR := (contDiff_divTensor hR.smooth).continuous
    have hL₁ : Integrable (fun x => ⟪divTensor (fun y => F y • R y - L y • S y) x, G x⟫_ℝ)
        (round n) := round_integrable_of_continuous
      ((contDiff_divTensor ((hR.smul hF).sub (hS.smul hL)).smooth).continuous.inner hG.continuous)
    have hL₂ : Integrable (fun x => ⟪divTensor S x, Y x⟫_ℝ) (round n) :=
      round_integrable_of_continuous
      ((contDiff_divTensor hS.smooth).continuous.inner hY.continuous)
    have hR₁ : Integrable (fun x => F x * ⟪divTensor R x, G x⟫_ℝ +
        ⟪R x (G x), G x⟫_ℝ) (round n) := round_integrable_of_continuous
      ((hF.continuous.mul (hDR.inner hG.continuous)).add
        ((hR.smooth.continuous.clm_apply hG.continuous).inner hG.continuous))
    have hB := (contDiff_gradS hb).continuous
    have hR₂ : Integrable (fun x => ρ x * (⟪A x (F x • gradS b x - b x • G x), H x⟫_ℝ -
        2 * L x * ⟪A x (gradS b x), G x⟫_ℝ)) (round n) := round_integrable_of_continuous (h.1.continuous.mul
      (((h.2.1.continuous.clm_apply
        ((hF.continuous.smul hB).sub (hb.continuous.smul hG.continuous))).inner hH.continuous).sub
      (((hL.continuous.const_mul 2).mul
        ((h.2.1.continuous.clm_apply hB).inner hG.continuous)))))
    rw [← integral_add hL₁ hL₂, ← integral_add hR₁ hR₂]
    apply integral_congr_ae
    apply (round_support n).mono
    intro x hx
    change ⟪divTensor (fun y => F y • R y - L y • S y) x, G x⟫_ℝ + ⟪divTensor S x, Y x⟫_ℝ =
      (F x * ⟪divTensor R x, G x⟫_ℝ + ⟪R x (G x), G x⟫_ℝ) +
      ρ x * (⟪A x (F x • gradS b x - b x • G x), H x⟫_ℝ -
        2 * L x * ⟪A x (gradS b x), G x⟫_ℝ)
    rw [hDivEq x hx, round_div_weighted_chargeStress hn h hb hx]
    simp only [Y, inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, map_sub, map_smul]
    rw [hAs.symmetric x hx (H x) (G x), real_inner_comm (A x (G x)) (H x)]
    ring
  change 0 = -s⁻¹ * (∫ x, ⟪J (s • covD Y x + T x), J (Z x)⟫_ℝ ∂round n) -
    s⁻¹ * (∫ x, q x * r x - ⟪J (T x), J (P x)⟫_ℝ ∂round n) -
    s * (∫ x, ⟪G x, Y x⟫_ℝ ∂round n) +
    (∫ x, ⟪divTensor (fun y => q y • proj y - T y) x, G x⟫_ℝ ∂round n) +
    ∫ x, ⟪divTensor (fun y => r y • proj y - P y) x, Y x⟫_ℝ ∂round n at hStart
  rw [hPair, hTrace, hIdT, hIdS] at hStart
  change 0 = -s⁻¹ * (∫ x, ⟪J (F x • Zo x - L x • Z x), J (Z x)⟫_ℝ ∂round n)
      - s⁻¹ * (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) * (1 - hsSq (B x)) ∂round n)
      + s⁻¹ * (∫ x, F x * ρ x * b x * (p x - ⟪J (B x), J (U x)⟫_ℝ) ∂round n)
      - s * (∫ x, ⟪G x, Y x⟫_ℝ ∂round n)
      + (∫ x, F x * ⟪divTensor R x, G x⟫_ℝ + ⟪R x (G x), G x⟫_ℝ ∂round n)
      + ∫ x, ρ x * (⟪A x (F x • gradS b x - b x • G x), H x⟫_ℝ -
          2 * L x * ⟪A x (gradS b x), G x⟫_ℝ) ∂round n
  linear_combination hStart + hPairDiv

/-- The physical mixed volume and weighted integrals of (M.3). -/
theorem round_twoStress (hn : 0 < n) (s : ℝ) (hs : 0 < s)
    {ρ F L b w p : Amb n → ℝ} {A U : Amb n → End n}
    (h : SmoothPair ρ A) (hU : IsRoundSymmetricTensor U)
    (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L) (hb : ContDiff ℝ ∞ b)
    (hw : ContDiff ℝ ∞ w) (hp : ContDiff ℝ ∞ p)
    (hTraceU : ∀ x, ‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (U x).toLinearMap = p x)
    (hFcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS F x)
    (hLcharge : ∀ x, ‖x‖ = Real.sqrt n → ρ x * w x - p x = -s * lapS L x) :
    let J : End n →ₗ[ℝ] TensorCoordinates n := tensorCoordinates
    let C : Amb n → End n := fun x => roundChargeTensor ρ A w x - U x
    let R := twoStressR ρ A U w p
    let Z := correctedTensor ρ A s F b
    let Zo : Amb n → End n := fun x => s • hessS L x + C x
    let Y : Amb n → Amb n := fun x => F x • gradS L x - L x • gradS F x
    0 = -s⁻¹ * (∫ x, ⟪J (F x • Zo x - L x • Z x), J (Z x)⟫_ℝ ∂round n)
      - s⁻¹ * (∫ x, ρ x ^ 2 * b x * (F x * w x - L x * b x) *
          (1 - hsSq (complement A x)) ∂round n)
      + s⁻¹ * (∫ x, F x * b x * (p x - ⟪J (complement A x), J (U x)⟫_ℝ) ∂weighted ρ)
      - s * (∫ x, ⟪gradS F x, Y x⟫_ℝ ∂round n)
      + (∫ x, F x * ⟪divTensor R x, gradS F x⟫_ℝ +
          ⟪R x (gradS F x), gradS F x⟫_ℝ ∂round n)
      + ∫ x, ⟪A x (F x • gradS b x - b x • gradS F x), gradS L x⟫_ℝ -
          2 * L x * ⟪A x (gradS b x), gradS F x⟫_ℝ ∂weighted ρ := by
  have hEq := round_twoStress_volume hn s hs h hU hF hL hb hw hp hTraceU hFcharge hLcharge
  dsimp only at hEq ⊢
  rw [weighted_integral_eq_mul h, weighted_integral_eq_mul h]
  have hReassoc :
      (∫ x, ρ x * (F x * b x * (p x -
        ⟪tensorCoordinates (complement A x), tensorCoordinates (U x)⟫_ℝ)) ∂round n) =
      ∫ x, F x * ρ x * b x * (p x -
        ⟪tensorCoordinates (complement A x), tensorCoordinates (U x)⟫_ℝ) ∂round n := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by ring
  rw [hReassoc]
  exact hEq

end YauGap.Recovery
