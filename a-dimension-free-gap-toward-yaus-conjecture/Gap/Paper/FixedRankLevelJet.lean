module

public import Gap.Paper.FixedRankLevelBand
public import Gap.Paper.FixedRankMovingJet
public import Gap.Paper.FixedRankLocalizedJetBound
public import Gap.Selection.ActualBandSmoothMask
public import Gap.Selection.HeatBandGaussian

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankPrimitive_level_band_jet {B : ℝ} (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, L ≤ t → 2*(t+L) ≤ V.limit → ∀ (j : ℝ) (F : Amb n → FixedRank n rank),
      ContDiff ℝ ∞ F →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → F x = 0) →
      ∀ N ≥ (0:ℝ), FixedRankDualBound L F N →
      let U := fixedRankHeatPrimitiveSingle hn L F
      fixedRankRoundH1 L U ≤ 3*N ∧
      Real.sqrt (∫ x in {x | |V.level t x-j| ≤ B},
        ‖fixedRankScaledCutJet L (fun _ => 1) U x‖^2 ∂round n) ≤
        C*Real.exp (-c*j^2)*N := by
  obtain ⟨C,c,hC,hc,hLocalized⟩ := fixedRankHeat_moving_level_band
  let B₀ := 2*(B+3)+144*Real.log 2+2
  have hB₀ : 0 ≤ B₀ := by
    unfold B₀
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    positivity
  refine ⟨2*C*Real.exp (c*B₀^2),c/2,by positivity,half_pos hc,?_⟩
  intro n hn V t ht L hL hLt hLim j F hF hSF N hN hDual U
  have hU : ContDiff ℝ ∞ U := fixedRankHeatPrimitiveSingle_contDiff hn hL.le hF
  have hGlobal := fixedRankPrimitive_dual_to_H1 hn hF hL.le hL hN hDual
  rw [div_self hL.ne'] at hGlobal
  refine ⟨by convert hGlobal using 1 <;> norm_num,?_⟩
  have htU : 2*t ≤ V.limit := by linarith only [hL,hLim]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.smooth_mask ht htU hB j
  let W := fixedRankJetTest L χ U
  let E := fixedRankCutEnergy L χ U
  let z := Real.log ((t+L)/t)
  let d := max 0 (|j|-2*(B+3)-144*z-2)
  have hE : 0 ≤ E := fixedRankCutEnergy_nonneg _ _ _
  have hW : ContDiff ℝ ∞ W := fixedRankJetTest_smooth L hχ hU
  have hDW := fixedRankJetTest_dual hn hL.le hχ hU
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
  have hPair : roundFixedRankPair n W U = E := by
    rw [fixedRankJetTest_pair_cutJet hn hL.le hχ hU hU]
    simp only [E,fixedRankCutEnergy,real_inner_self_eq_norm_sq]
  have h := (hLocalized n hn V t ht L hL hLim
    (B+3) j W F hW hF
    (fun x hx h => fixedRankJetTest_zero_of_eventually_zero L (hχZero x hx h))
    (fun x hx h => hSF x hx (by linarith only [h]))
    L hL (Real.sqrt E) (Real.sqrt_nonneg _) N hN hDW hDual).1
  change |∫ l in 0..L,roundFixedRankPair n W (fixedRankRotationHeat hn (Real.toNNReal l) F)| ≤
    C*(1+L/L)*Real.exp (-c*d^2)*Real.sqrt E*N at h
  rw [← fixedRankPrimitive_pair_integral hn hL.le hW.continuous hF,hPair,abs_of_nonneg hE,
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
  have hEI : Integrable (fun x => ‖fixedRankScaledCutJet L χ U x‖^2) (round n) :=
    (Smoothing.round_param n).integrable ((fixedRankScaledCutJet_continuous L hχ.continuous hU).norm.pow 2)
  let S := {x | |V.level t x-j| ≤ B}
  have hω := round_support n
  have hAC : ∀ᵐ x ∂(round n).restrict S, x ∈ S := by
    have hlog : Measurable (fun x => V.level t x-j) :=
      (V.measurable_level.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    exact ae_restrict_mem (measurableSet_le (continuous_abs.measurable.comp hlog) measurable_const)
  have hDiff : (∫ x in S,‖fixedRankScaledCutJet L (fun _ => 1) U x‖^2 ∂round n) ≤ E := by
    have he : (fun x => ‖fixedRankScaledCutJet L (fun _ => 1) U x‖^2) =ᵐ[(round n).restrict S]
        fun x => ‖fixedRankScaledCutJet L χ U x‖^2 := by
      filter_upwards [ae_restrict_of_ae hω,hAC] with x hx hxS
      have hχx := hχOne x hx hxS
      simp only [fixedRankScaledCutJet,hχx]
    rw [integral_congr_ae he]
    exact setIntegral_le_integral hEI (ae_of_all _ fun _ => sq_nonneg _)
  have hEnd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (show 0 ≤ 2*C by positivity)) hN
  exact (Real.sqrt_le_sqrt hDiff).trans (hRoot.trans (hEnd.trans_eq (by ring)))

end YauGap.Selection
