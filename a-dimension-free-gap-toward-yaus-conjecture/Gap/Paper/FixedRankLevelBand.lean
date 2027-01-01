module

public import Gap.Paper.FixedRankMovingBand
public import Gap.Selection.MovingHeatLevel

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankHeat_moving_level_band :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L > 0, 2*(t+L) ≤ V.limit → ∀ (B j : ℝ) (F G : Amb n → FixedRank n rank),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x-j| → F x = 0) →
      (∀ x, ‖x‖ = Real.sqrt n → B < |V.level t x| → G x = 0) →
      ∀ scale > 0, ∀ N₁ ≥ (0:ℝ), ∀ N₂ ≥ (0:ℝ), FixedRankDualBound scale F N₁ → FixedRankDualBound scale G N₂ →
      let d := max 0 (|j|-2*B-144*Real.log ((t+L)/t)-2)
      let f l := roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)
      |∫ l in 0..L,f l| ≤ C*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ ∧
      L*|f L| ≤ C*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ := by
  obtain ⟨C,c,hC,hc,hFar⟩ := fixedRankPrimitive_localized_by_level (show (0:ℝ)<174 by norm_num)
  let K := C+4*Real.exp c
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,c,hK,hc,?_⟩
  intro n hn V t ht L hL hLim B j F G hF hG hSF hSG scale hScalePos N₁ h₁ N₂ h₂ hDF hDG
  let d := max 0 (|j|-2*B-144*Real.log ((t+L)/t)-2)
  let f l := roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)
  change |∫ l in 0..L,f l| ≤ K*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ ∧
    L*|f L| ≤ K*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂
  by_cases hFarD : 1 ≤ d
  · have hd : d = |j|-2*B-144*Real.log ((t+L)/t)-2 := by
      have hPos : 0 ≤ |j|-2*B-144*Real.log ((t+L)/t)-2 := by
        by_contra ht'
        have he : d = 0 := max_eq_left (le_of_not_ge ht')
        linarith only [he,hFarD]
      exact max_eq_right hPos
    obtain ⟨g,a,hg,hJ,hCentral,hShifted⟩ := V.separate ht (show t ≤ t+L by linarith only [hL]) hLim B j
    have hgL (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖gradS g x‖ ≤ 174/Real.sqrt L :=
      (hJ x hx).trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hL)
        (Real.sqrt_le_sqrt (by linarith only [ht])))
    have h := hFar n hn g hg L hL hgL a d hFarD F G hF hG
      (fun x hx h => hSF x hx (by
        by_contra hh
        exact (not_le_of_gt h) (hd.symm ▸ hShifted x hx (le_of_not_gt hh))))
      (fun x hx h => hSG x hx (by
        by_contra hh
        exact (not_le_of_gt h) (hCentral x hx (le_of_not_gt hh))))
      scale hScalePos N₁ h₁ N₂ h₂ hDF hDG
    have hMono : C*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ ≤ K*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    exact ⟨h.1.trans hMono,h.2.trans hMono⟩
  · have hD : d^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (le_max_left (0:ℝ) _) (le_of_not_ge hFarD) 2
    have hExp : Real.exp (-c) ≤ Real.exp (-c*d^2) := Real.exp_le_exp.mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left hD hc.le])
    have hScalar : 4 ≤ K*Real.exp (-c*d^2) := by
      have hK₁ : 4*Real.exp c ≤ K := le_add_of_nonneg_left hC.le
      have h := (mul_le_mul_of_nonneg_left hExp (show 0 ≤ 4*Real.exp c by positivity)).trans
        (mul_le_mul_of_nonneg_right hK₁ (Real.exp_nonneg _))
      rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at h
      exact h
    have hScale' := mul_le_mul_of_nonneg_right hScalar (show 0 ≤ 1+L/scale by positivity)
    have hH := fixedRankPrimitive_dual_pair hn hG hL.le hScalePos h₁ h₂ hDF hDG
    rw [show roundFixedRankPair n F (fixedRankHeatPrimitiveSingle hn L G) = ∫ l in 0..L,f l by
      rw [roundFixedRankPair_comm]
      unfold fixedRankHeatPrimitiveSingle f
      rw [fixedRankPair_timeIntegral hL.le (fixedRankRotationHeat_joint_continuous hn hG) hF.continuous]
      exact intervalIntegral.integral_congr (fun l _ => roundFixedRankPair_comm _ _)] at hH
    have hE := fixedRankHeat_endpoint_dual_bound hn hF hG hL hScalePos h₁ h₂ hDF hDG
    have hNe : 4+L/scale ≤ K*(1+L/scale)*Real.exp (-c*d^2) := by
      have hh : 0 ≤ L/scale := by positivity
      nlinarith only [hh,hScale']
    exact ⟨hH.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((show 2+L/scale ≤ 4+L/scale by linarith).trans hNe) h₁) h₂),
      hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNe h₁) h₂)⟩

end YauGap.Selection
