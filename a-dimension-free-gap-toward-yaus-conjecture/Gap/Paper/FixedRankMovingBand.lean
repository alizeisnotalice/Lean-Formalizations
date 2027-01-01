module

public import Gap.Paper.FixedRankPrimitiveDual
public import Gap.Selection.LocalizedActualScale

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem exponentialFixedRank_zero (F : Amb n → FixedRank n rank) : exponentialFixedRank (fun _ => 0) F = F := by
  funext x
  change Real.exp 0 • F x = F x
  rw [Real.exp_zero,one_smul]

theorem fixedRankHeat_endpoint_dual_bound (hn : 0 < n)
    {F G : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    {L t N₁ N₂ : ℝ} (hL : 0 < L) (ht : 0 < t) (h₁ : 0 ≤ N₁) (h₂ : 0 ≤ N₂)
    (hD₁ : FixedRankDualBound t F N₁) (hD₂ : FixedRankDualBound t G N₂) :
    L*|roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal L) G)| ≤ (4+L/t)*N₁*N₂ := by
  have hGrad (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : ‖gradS (fun _ : Amb n => (0:ℝ)) x‖ ≤ 0 := by
    unfold gradS gradient
    rw [fderiv_const_apply,map_zero,map_zero,norm_zero]
  have h := fixedRankHeat_weighted_dual_pair hn hF hG (φ := fun _ => 0) contDiff_const
    (Λ := 0) (show 0 ≤ (0:ℝ) from le_rfl) hL ht h₁ h₂ hGrad
    (by simpa only [neg_zero,exponentialFixedRank_zero] using hD₁)
    (by simpa only [exponentialFixedRank_zero] using hD₂)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_mul,Real.exp_zero,mul_one] at h
  refine (mul_le_mul_of_nonneg_left h hL.le).trans_eq ?_
  field_simp [hL.ne',ht.ne']
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint and primitive estimates on the actual moving geometric
level bands, including the unseparated bands. Here `j` is the
logarithm of the ratio of the dyadic center to the central scale. -/
theorem fixedRankHeat_actual_moving_band :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (s ε b M : ℝ), 0 < s → ∀ hε : 0 < ε, 0 ≤ b → 0 ≤ M →
    ∀ (u q : RoundDomain n), (∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M) →
      weightedH2Value p q ≠ 0 →
    (∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0) →
    ∀ t > 0, ∀ L > 0, 2*(t+L) ≤ ε^2/32 → ∀ (B j : ℝ) (F G : Amb n → FixedRank n rank),
      ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
      (∀ x, ‖x‖ = Real.sqrt n → B < |Real.log (v t x)-Real.log s-j| → F x = 0) →
      (∀ x, ‖x‖ = Real.sqrt n → B < |Real.log (v t x)-Real.log s| → G x = 0) →
      ∀ scale > 0, ∀ N₁ ≥ (0:ℝ), ∀ N₂ ≥ (0:ℝ), FixedRankDualBound scale F N₁ → FixedRankDualBound scale G N₂ →
      let d := max 0 (|j|-2*B-144*Real.log ((t+L)/t)-2)
      let f l := roundFixedRankPair n F (fixedRankRotationHeat hn (Real.toNNReal l) G)
      |∫ l in 0..L,f l| ≤ C*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ ∧
      L*|f L| ≤ C*(1+L/scale)*Real.exp (-c*d^2)*N₁*N₂ := by
  obtain ⟨C,c,hC,hc,hFar⟩ := fixedRankPrimitive_localized_by_level (show (0:ℝ)<174 by norm_num)
  let K := C+4*Real.exp c
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,c,hK,hc,?_⟩
  intro n hn ρ A p pair s ε b M hs hε hb hM u q hq hq₀ hu t ht L hL hLim
    B j F G hF hG v hSF hSG scale hScalePos N₁ h₁ N₂ h₂ hDF hDG
  have hv : v = movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q) := rfl
  rw [hv] at hSF hSG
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
    obtain ⟨g,a,hg,hJ,hCentral,hShifted⟩ := actual_moving_level_separation hn p pair hs hε hb hM
      u q hq hq₀ hu ht (show t ≤ t+L by linarith only [hL]) hLim B j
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
