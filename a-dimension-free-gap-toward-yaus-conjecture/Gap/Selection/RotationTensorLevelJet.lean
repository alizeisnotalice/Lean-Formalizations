module

public import Gap.Selection.RotationTensorLevelBand
public import Gap.Selection.RotationTensorLocalizedJetBound
public import Gap.Selection.HeatBandGaussian

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

theorem tensorPrimitive_pair_integral (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → End n} (hF : Continuous F) (hG : ContDiff ℝ ∞ G) :
    roundTensorPair n F (tensorHeatPrimitive hn L G) =
      ∫ l in 0..L,roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) := by
  rw [roundTensorPair_comm]
  unfold tensorHeatPrimitive
  rw [roundTensorPair_time_integral hL (tensorRotationHeat_joint_continuous hn hG.continuous) hF]
  exact intervalIntegral.integral_congr (fun l _ => roundTensorPair_comm _ _)

theorem tensorPrimitive_level_band_jet {B : ℝ} (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, L ≤ t → 2*(t+L) ≤ V.limit → ∀ (j : ℝ) (F : Amb n → End n),
      ContDiff ℝ ∞ F →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → F x = 0) →
      ∀ N ≥ (0:ℝ), TensorDualBound L F N →
      let U := tensorHeatPrimitive hn L F
      tensorRoundH1 L U ≤ 3*N ∧
      Real.sqrt (∫ x in {x | |V.level t x-j| ≤ B},
        ‖tensorScaledCutJet L (fun _ => 1) U x‖^2 ∂round n) ≤
        C*Real.exp (-c*j^2)*N := by
  obtain ⟨C,c,hC,hc,hLocalized⟩ := tensorHeat_moving_level_band
  let B₀ := 2*(B+3)+144*Real.log 2+2
  have hB₀ : 0 ≤ B₀ := by
    unfold B₀
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  refine ⟨2*C*Real.exp (c*B₀^2),c/2,by positivity,half_pos hc,?_⟩
  intro n hn V t ht L hL hLt hLim j F hF hSF N hN hDual U
  have hU : ContDiff ℝ ∞ U := tensorHeatPrimitive_smooth hn hL.le hF
  have hGlobal := tensorHeatPrimitive_dual_to_H1 hn hF hL.le hL hN hDual
  rw [div_self hL.ne'] at hGlobal
  refine ⟨by convert hGlobal using 1 <;> norm_num,?_⟩
  have htU : 2*t ≤ V.limit := by linarith only [hL,hLim]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.smooth_mask ht htU hB j
  let W := tensorJetTest L χ U
  let E := tensorCutEnergy L χ U
  let z := Real.log ((t+L)/t)
  let d := max 0 (|j|-2*(B+3)-144*z-2)
  have hE : 0 ≤ E := tensorCutEnergy_nonneg _ _ _
  have hW : ContDiff ℝ ∞ W := tensorJetTest_smooth L hχ hU
  have hDW := tensorJetTest_dual hn hL.le hχ hU
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
  have hPair : roundTensorPair n W U = E := by
    rw [tensorJetTest_pair_cutJet hn hL.le hχ hU hU]
    simp only [E,tensorCutEnergy,real_inner_self_eq_norm_sq]
  have h := (hLocalized n hn V t ht L hL hLim
    (B+3) j W F hW hF
    (fun x hx h => tensorJetTest_zero_of_eventually_zero L (hχZero x hx h))
    (fun x hx h => hSF x hx (by linarith only [h]))
    L hL (Real.sqrt E) (Real.sqrt_nonneg _) N hN hDW hDual).1
  change |∫ l in 0..L,roundTensorPair n W (tensorRotationHeat hn (Real.toNNReal l) F)| ≤
    C*(1+L/L)*Real.exp (-c*d^2)*Real.sqrt E*N at h
  rw [← tensorPrimitive_pair_integral hn hL.le hW.continuous hF,hPair,abs_of_nonneg hE,
    div_self hL.ne',show (1:ℝ)+1 = 2 by norm_num] at h
  have hRoot : Real.sqrt E ≤ (2*C)*Real.exp (-c*d^2)*N := by
    by_cases hZ : Real.sqrt E = 0
    · rw [hZ]
      positivity
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hZ))
    rw [← pow_two,Real.sq_sqrt hE]
    exact h.trans_eq (by ring)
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
  have hEI : Integrable (fun x => ‖tensorScaledCutJet L χ U x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((tensorScaledCutJet_continuous L hχ.continuous hU).norm.pow 2)
  let S := {x | |V.level t x-j| ≤ B}
  have hω := round_support n
  have hAC : ∀ᵐ x ∂(round n).restrict S, x ∈ S := by
    have hlog : Measurable (fun x => V.level t x-j) :=
      (V.measurable_level.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    exact ae_restrict_mem (measurableSet_le (continuous_abs.measurable.comp hlog) measurable_const)
  have hDiff : (∫ x in S,‖tensorScaledCutJet L (fun _ => 1) U x‖^2 ∂round n) ≤ E := by
    have he : (fun x => ‖tensorScaledCutJet L (fun _ => 1) U x‖^2) =ᵐ[(round n).restrict S]
        fun x => ‖tensorScaledCutJet L χ U x‖^2 := by
      filter_upwards [ae_restrict_of_ae hω,hAC] with x hx hxS
      have hχx := hχOne x hx hxS
      simp only [tensorScaledCutJet,hχx]
    rw [integral_congr_ae he]
    exact setIntegral_le_integral hEI (ae_of_all _ fun _ => sq_nonneg _)
  have hEnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (show 0 ≤ 2*C by positivity)) hN
  exact (Real.sqrt_le_sqrt hDiff).trans (hRoot.trans (hEnd.trans_eq (by ring)))

end YauGap.Selection
