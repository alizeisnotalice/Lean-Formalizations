module

public import Gap.Selection.RotationTensorLevelJet
public import Gap.Selection.RotationTensorDistributionEndpoint

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensor_band_jet_from_test (hn : 0 < n) (V : MovingHeatLevel n)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ V.limit) {B : ℝ} (hB : 0 ≤ B) (j : ℝ)
    {scale : ℝ} (hScale : 0 < scale) {U : Amb n → End n} (hU : ContDiff ℝ ∞ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hReceiver : ∀ (W : Amb n → End n), ContDiff ℝ ∞ W →
      (∀ x, ‖x‖ = Real.sqrt n → B+3 < |V.level t x-j| → W x = 0) →
      ∀ N₁ ≥ (0:ℝ), TensorDualBound scale W N₁ →
        |roundTensorPair n W U| ≤ M*N₁) :
    Real.sqrt (∫ x in {x | |V.level t x-j| ≤ B},
      ‖tensorScaledCutJet scale (fun _ => 1) U x‖^2 ∂round n) ≤ M := by
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.smooth_mask ht htU hB j
  let W := tensorJetTest scale χ U
  let E := tensorCutEnergy scale χ U
  have hE : 0 ≤ E := tensorCutEnergy_nonneg _ _ _
  have hW : ContDiff ℝ ∞ W := tensorJetTest_smooth scale hχ hU
  have hDW := tensorJetTest_dual hn hScale.le hχ hU
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
  have hPair : roundTensorPair n W U = E := by
    rw [tensorJetTest_pair_cutJet hn hScale.le hχ hU hU]
    simp only [E,tensorCutEnergy,real_inner_self_eq_norm_sq]
  have h := hReceiver W hW (fun x hx h => tensorJetTest_zero_of_eventually_zero scale (hχZero x hx h))
    (Real.sqrt E) (Real.sqrt_nonneg _) hDW
  rw [hPair,abs_of_nonneg hE] at h
  have hRoot : Real.sqrt E ≤ M := by
    by_cases hZ : Real.sqrt E = 0
    · rw [hZ]
      exact hM
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hZ))
    rw [← pow_two,Real.sq_sqrt hE]
    exact h
  have hEI : Integrable (fun x => ‖tensorScaledCutJet scale χ U x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((tensorScaledCutJet_continuous scale hχ.continuous hU).norm.pow 2)
  let S := {x | |V.level t x-j| ≤ B}
  have hω := round_support n
  have hAC : ∀ᵐ x ∂(round n).restrict S, x ∈ S := by
    have hlog : Measurable (fun x => V.level t x-j) :=
      (V.measurable_level.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    exact ae_restrict_mem (measurableSet_le (continuous_abs.measurable.comp hlog) measurable_const)
  have hDiff : (∫ x in S,‖tensorScaledCutJet scale (fun _ => 1) U x‖^2 ∂round n) ≤ E := by
    have he : (fun x => ‖tensorScaledCutJet scale (fun _ => 1) U x‖^2) =ᵐ[(round n).restrict S]
        fun x => ‖tensorScaledCutJet scale χ U x‖^2 := by
      filter_upwards [ae_restrict_of_ae hω,hAC] with x hx hxS
      have hχx := hχOne x hx hxS
      simp only [tensorScaledCutJet,hχx]
    rw [integral_congr_ae he]
    exact setIntegral_le_integral hEI (ae_of_all _ fun _ => sq_nonneg _)
  exact (Real.sqrt_le_sqrt hDiff).trans hRoot

/-- A shorter primitive retains the receiver scale; the scaled heat
endpoint has the same band bound, also for the common moving scale. -/
theorem tensor_level_band_heat_operators {B : ℝ} (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, L ≤ t → 2*(t+L) ≤ V.limit →
    ∀ scale > 0, L ≤ scale → ∀ (j : ℝ) (F : SmoothTensorFields n),
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → F.val x = 0) →
      ∀ N ≥ (0:ℝ), TensorDualBound scale F.val N →
      let S := {x : Amb n | |V.level t x-j| ≤ B}
      let P := tensorHeatPrimitive hn L F.val
      let H := (tensorHeatEndField hn L F).val
      (Real.sqrt (∫ x in S, ‖tensorScaledFullJet scale P x‖^2 ∂round n) ≤ C*Real.exp (-c*j^2)*N) ∧
      (Real.sqrt (∫ x in S, ‖tensorScaledFullJet scale H x‖^2 ∂round n) ≤ C*Real.exp (-c*j^2)*N) := by
  obtain ⟨C,c,hC,hc,hLocalized⟩ := tensorHeat_moving_level_band
  let B₀ := 2*(B+3)+144*Real.log 2+2
  have hB₀ : 0 ≤ B₀ := by
    unfold B₀
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  refine ⟨2*C*Real.exp (c*B₀^2),c/2,by positivity,half_pos hc,?_⟩
  intro n hn V t ht L hL hLt hLim scale hScale hLScale j F hF N hN hDual S P H
  let z := Real.log ((t+L)/t)
  let d := max 0 (|j|-2*(B+3)-144*z-2)
  let M := 2*C*Real.exp (c*B₀^2)*Real.exp (-(c/2)*j^2)*N
  have hM : 0 ≤ M := by unfold M; positivity
  have hz : z ≤ Real.log 2 :=
    Real.log_le_log (by positivity : 0 < (t+L)/t) ((div_le_iff₀ ht).2 (by linarith only [hLt]))
  have hd : max 0 (|j|-B₀) ≤ d := by
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    dsimp only [B₀]
    linarith only [hz]
  have hD : (max 0 (|j|-B₀))^2 ≤ d^2 := pow_le_pow_left₀ (le_max_left _ _) hd 2
  have hExp : Real.exp (-c*d^2) ≤ Real.exp (c*B₀^2)*Real.exp (-(c/2)*j^2) :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hc.le))).trans
      (gaussian_padded_band hc.le hB₀)
  have hN₁ (a : ℝ) (ha : 0 ≤ a) :
      C*(1+L/scale)*Real.exp (-c*d^2)*a*N ≤ M*a := by
    have hRatio : 1+L/scale ≤ 2 := by linarith only [(div_le_one hScale).2 hLScale]
    calc
      _ ≤ C*2*(Real.exp (c*B₀^2)*Real.exp (-(c/2)*j^2))*a*N := by
        gcongr
      _ = _ := by unfold M; ring
  have hBoth (W : Amb n → End n) (hW : ContDiff ℝ ∞ W)
      (hSupp : ∀ x, ‖x‖ = Real.sqrt n → B+3 < |V.level t x-j| → W x = 0)
      (a : ℝ) (ha : 0 ≤ a) (hWDual : TensorDualBound scale W a) :
      |roundTensorPair n W P| ≤ M*a ∧ |roundTensorPair n W H| ≤ M*a := by
    have h := hLocalized n hn V t ht L hL hLim (B+3) j W F.val hW (smoothTensor F) hSupp
      (fun x hx hFar => hF x hx (by linarith only [hFar])) scale hScale a ha N hN hWDual hDual
    change |∫ l in 0..L,roundTensorPair n W (tensorRotationHeat hn (Real.toNNReal l) F.val)| ≤ _ ∧
      L*|roundTensorPair n W (tensorRotationHeat hn (Real.toNNReal L) F.val)| ≤ _ at h
    have hP : roundTensorPair n W P =
        ∫ l in 0..L,roundTensorPair n W (tensorRotationHeat hn (Real.toNNReal l) F.val) :=
      tensorPrimitive_pair_integral hn hL.le hW.continuous (smoothTensor F)
    have hH : |roundTensorPair n W H| =
        L*|roundTensorPair n W (tensorRotationHeat hn (Real.toNNReal L) F.val)| := by
      rw [show roundTensorPair n W H = L*roundTensorPair n W
          (tensorRotationHeat hn (Real.toNNReal L) F.val) from tensorHeatEndField_pair hn L ⟨W,hW⟩ F,
        abs_mul,abs_of_nonneg hL.le]
    exact ⟨(congrArg abs hP).trans_le (h.1.trans (hN₁ a ha)),hH.trans_le (h.2.trans (hN₁ a ha))⟩
  have htU : 2*t ≤ V.limit := by linarith only [hLim,hL]
  exact ⟨tensor_band_jet_from_test hn V ht htU hB j hScale
       (tensorHeatPrimitive_smooth hn hL.le (smoothTensor F)) hM
       (fun W hW hSupp a ha hWDual => (hBoth W hW hSupp a ha hWDual).1),
    tensor_band_jet_from_test hn V ht htU hB j hScale (smoothTensor (tensorHeatEndField hn L F)) hM
       (fun W hW hSupp a ha hWDual => (hBoth W hW hSupp a ha hWDual).2)⟩

end YauGap.Selection
