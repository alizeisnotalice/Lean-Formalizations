module

public import Gap.Geometry.CurlJetFunctional
public import Gap.Selection.RankThreeSummedLevelHeat

/-! # Actual common-scale curl primitive estimates used in (M.18) -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 750000 in
theorem actual_local_curl_summation {B₁ : ℝ} (hB₁ : 0 ≤ B₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n)
      (T : ℝ), 0 < T → T ≤ 1 → ∀ h > 0, h ≤ 1 → 2*(1+h)*T ≤ V.limit →
      ∀ P : ℝ → Amb n → End n, (∀ r, ContDiff ℝ ∞ (P r)) →
      let τ := volume.restrict {r | Real.exp r ≤ T}
      let L r := h*Real.exp r
      let F r := localCurlPrimitive hn (L r) (P r)
      (∀ r, Real.exp r ≤ T → ∀ x, ‖x‖ = Real.sqrt n →
        B₁ < |V.level (Real.exp r) x| → roundCurlRankThree (P r) x = 0) →
      ∀ N : ℝ → ℝ, Integrable (fun r => (N r)^2) τ →
      (∀ r, Real.exp r ≤ T →
        0 ≤ N r ∧ RankThreeDualBound (L r) (roundCurlRankThree (P r)) (N r)) →
      AEStronglyMeasurable (fun r => (rankThreeRoundH1 (L r) (F r))^2) τ →
      StronglyMeasurable (Function.uncurry (fun r => rankThreeFullJet (F r))) →
      AEStronglyMeasurable (fun r => (∫ x, ‖F r x‖^2 ∂round n) +
        (∫ x, rankThreeLieEnergy (F r) x ∂round n)) τ →
      let E r := (∫ x, ‖F r x‖^2 ∂round n) + (∫ x, rankThreeLieEnergy (F r) x ∂round n)
      Integrable E τ ∧ (∫ r,E r ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧
      ∀ J : Amb n → RankThreeValueJet n, StronglyMeasurable J →
        Integrable (fun x => ‖J x‖^2) (round n) →
        Integrable (fun r => ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n) τ ∧
        |∫ r, ∫ x, ⟪rankThreeFullJet (F r) x,J x⟫_ℝ ∂round n ∂τ| ≤
          C*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖J x‖^2 ∂round n) := by
  obtain ⟨C,hC,hsum⟩ := rankThree_summed_heat_level_jet hB₁
  refine ⟨C,hC,?_⟩
  intro n hn V T hT hT₁ h hh hh₁ hlim P hP τ L F hSupport N hN hDual hFmeas hJet hEmeas E
  let C₀ r := roundCurlRankThree (P r)
  have hC₀ (r : ℝ) : ContDiff ℝ ∞ (C₀ r) := roundCurlRankThree_contDiff (hP r)
  have hs := hsum n hn V T hT hT₁ h hh hh₁ hlim C₀ hC₀ hSupport N hN hDual hFmeas hJet
  change (∫ r,(rankThreeRoundH1 (L r) (F r))^2 ∂τ) ≤ 9*(∫ r,(N r)^2 ∂τ) ∧ _ at hs
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hPos (r : ℝ) : 0 ≤ E r := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun x => by unfold rankThreeLieEnergy; positivity)
  have hH1 (r : ℝ) (hr : Real.exp r ≤ T) : E r ≤ (rankThreeRoundH1 (L r) (F r))^2 := by
    have hL : 0 < L r := mul_pos hh (Real.exp_pos _)
    have hL₁ : L r ≤ 1 := (mul_le_of_le_one_left (Real.exp_nonneg r) hh₁).trans (hr.trans hT₁)
    have hInv : 1 ≤ (L r)⁻¹ := (one_le_inv₀ hL).mpr hL₁
    have hM : 0 ≤ ∫ x, ‖F r x‖^2 ∂round n := integral_nonneg fun _ => sq_nonneg _
    have hE : 0 ≤ ∫ x, rankThreeLieEnergy (F r) x ∂round n :=
      integral_nonneg fun x => by unfold rankThreeLieEnergy; positivity
    unfold rankThreeRoundH1
    simp_rw [rankThreeJet_normSq]
    rw [Real.sq_sqrt (add_nonneg hE (mul_nonneg (inv_nonneg.mpr hL.le) hM))]
    change (∫ x, ‖F r x‖^2 ∂round n) + (∫ x, rankThreeLieEnergy (F r) x ∂round n) ≤ _
    have hm := mul_le_mul_of_nonneg_right hInv hM
    linarith only [hm]
  have hIntH1 : Integrable (fun r => (rankThreeRoundH1 (L r) (F r))^2) τ := by
    apply (hN.const_mul 9).mono' hFmeas
    filter_upwards [hAE] with r hr
    have hcl := rankThreePrimitive_dual_to_H1 hn (hC₀ r) (mul_pos hh (Real.exp_pos r)).le
      (mul_pos hh (Real.exp_pos r)) (hDual r hr).1 (hDual r hr).2
    have hcl' : rankThreeRoundH1 (L r) (F r) ≤ 3*N r := by
      change rankThreeRoundH1 (L r) (F r) ≤ (2+L r/L r)*N r at hcl
      rwa [div_self (ne_of_gt (mul_pos hh (Real.exp_pos r))),show (2:ℝ)+1=3 by norm_num] at hcl
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (rankThreeRoundH1_nonneg _ _) hcl' 2).trans_eq (by ring)
  have hI : Integrable E τ := hIntH1.mono' hEmeas (hAE.mono fun r hr => by
    rw [Real.norm_of_nonneg (hPos r)]
    exact hH1 r hr)
  exact ⟨hI,(integral_mono_ae hI hIntH1 (hAE.mono hH1)).trans hs.1,hs.2⟩

end YauGap.Geometry
