module

public import Gap.Paper.FixedRankDistributionLocalized
public import Gap.Paper.FixedRankLevelJet
public import Gap.Selection.LpSquareRestriction

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankDistribution_band_jet {B : ℝ} (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, L ≤ t → 2*(t+L) ≤ V.limit →
    ∀ (j : ℝ) (Y : fixedRankSobolevSpace n rank L),
      FixedRankDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let U := fixedRankDistributionPrimitive (rank:=rank) hn hL hL.le Y
      ‖U‖ ≤ 3*‖Y‖ ∧
      ‖squareRestrict {x | |V.level t x-j| ≤ B} U.val‖ ≤ C*Real.exp (-c*j^2)*‖Y‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := fixedRankPrimitive_level_band_jet (rank:=rank) (show 0 ≤ B+4 by linarith)
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hLt hTime j Y hY U
  let K := fixedRankDistributionPrimitive (rank:=rank) hn hL hL.le
  refine ⟨(K.le_opNorm Y).trans ?_,?_⟩
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h := fixedRankDistributionPrimitive_norm (n := n) (rank:=rank) hn hL hL.le
    simpa only [K,div_self hL.ne',show (2:ℝ)+1 = 3 by norm_num] using h
  have htU : 2*t ≤ V.limit := by linarith only [hTime,hL]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.source_mask ht htU hB 0
  obtain ⟨F,f,hFZero,hF,hLim⟩ := fixedRankDistribution_approximate hn hL hY hχ
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
    (fun x hx => hχOne x hx.1 (by simpa only [sub_zero] using hx.2))
  let S := {x : Amb n | |V.level t x-j| ≤ B}
  let S₀ := {x : Amb n | |V.level t x-j| ≤ B+4}
  have hAt (k : ℕ) :
      ‖squareRestrict S (K (f k)).val‖ ≤ C*Real.exp (-c*j^2)*‖f k‖ := by
    unfold K
    rw [fixedRankDistributionPrimitive_load hn hL hL.le (smoothFixedRank (F k)) (hF k)]
    let W : SmoothFixedRankFields n rank := ⟨fixedRankHeatPrimitiveSingle hn L (F k).val,
      fixedRankHeatPrimitiveSingle_contDiff hn hL.le (smoothFixedRank (F k))⟩
    change ‖squareRestrict S (fixedRankScaledFullJetLp L W)‖ ≤ _
    rw [← Real.sqrt_sq (norm_nonneg (squareRestrict S (fixedRankScaledFullJetLp L W))),
      squareRestrict_normSq]
    have hEq : (fun x => ‖fixedRankScaledFullJetLp L W x‖^2) =ᵐ[(round n).restrict S]
        (fun x => ‖fixedRankScaledFullJet L W.val x‖^2) :=
      (ae_restrict_of_ae (fixedRankScaledFullJetLp_ae L W)).mono (fun _ hx =>
        congrArg (fun v : FixedRankValueJet n rank => ‖v‖^2) hx)
    rw [integral_congr_ae hEq]
    have hI : Integrable (fun x => ‖fixedRankScaledFullJet L W.val x‖^2) (round n) :=
      (Smoothing.round_param n).integrable
        ((fixedRankScaledCutJet_continuous L continuous_const (smoothFixedRank W)).norm.pow 2)
    have hSet : S ⊆ S₀ := fun x hx => hx.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 4))
    have hLe := setIntegral_mono_set (s := S) (t := S₀) hI.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hSet)
    apply (Real.sqrt_le_sqrt hLe).trans
    exact (hEst n hn V t ht L hL hLt hTime j (F k).val (smoothFixedRank (F k))
      (fun x hx hFar => hFZero k x (hχZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      ‖f k‖ (norm_nonneg _) ((hF k).dual hL.le)).2
  have hLeft : Tendsto (fun k => ‖squareRestrict S (K (f k)).val‖) atTop
      (𝓝 ‖squareRestrict S (K Y).val‖) :=
    (((continuous_squareRestrict S).comp (continuous_subtypeVal.comp K.continuous)).tendsto Y).comp hLim |>.norm
  have hRight : Tendsto (fun k => C*Real.exp (-c*j^2)*‖f k‖) atTop
      (𝓝 (C*Real.exp (-c*j^2)*‖Y‖)) := tendsto_const_nhds.mul hLim.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

end YauGap.Selection
