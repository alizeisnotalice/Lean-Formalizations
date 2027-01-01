module

public import Gap.Paper.FixedRankSupportedDistribution
public import Gap.Paper.FixedRankLevelBand

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

theorem fixedRankDistributionPrimitive_load (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    {Y : fixedRankSobolevSpace n rank t} {F : Amb n → FixedRank n rank} (hF : ContDiff ℝ ∞ F)
    (hRep : FixedRankDistributionLoad Y F) :
    fixedRankDistributionPrimitive (rank:=rank) hn ht hL Y =
      fixedRankSobolevJet n rank t ⟨fixedRankHeatPrimitiveSingle hn L F,
        fixedRankHeatPrimitiveSingle_contDiff hn hL hF⟩ := by
  apply denseHilbert_dual_unique (fixedRankSobolevJet n rank t) (fixedRankSobolevJet_dense n rank t)
  intro V
  rw [fixedRankDistributionPrimitive_test,real_inner_comm (fixedRankSobolevJet n rank t V),
    fixedRankSobolevJet_as_load hn ht.le V _,hRep]
  exact fixedRank_primitive_pair_symm hn hL hF (smoothFixedRank (fixedRankShiftLoad t V))

/-- W12 for genuinely supported rank-three distributions in the closed
Sobolev dual of the actual rotation jets. The source approximation is
strong in the dual norm and enlarges both bands by a fixed width. -/
theorem fixedRankDistributionPrimitive_moving_level_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : fixedRankSobolevSpace n rank scale,
      FixedRankDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      FixedRankDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,fixedRankDistributionPrimitive (rank:=rank) hn hs hL.le Z⟫_ℝ| ≤
        C*(1+L/scale)*Real.exp (-c*d^2)*‖Y‖*‖Z‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := fixedRankHeat_moving_level_band
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hTime B j scale hs Y Z hY hZ d
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have htU : 2*t ≤ V.limit := by linarith only [hL,hTime]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.source_mask ht htU hB₀ j
  obtain ⟨ψ,hψ,hψB,hψOne,hψZero⟩ := V.source_mask ht htU hB₀ 0
  obtain ⟨F,f,hFZero,hF,hf⟩ := fixedRankDistribution_approximate hn hs hY hχ
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
    (fun x hx => hχOne x hx.1 (hx.2.trans (le_max_right _ _)))
  obtain ⟨G,g,hGZero,hG,hg⟩ := fixedRankDistribution_approximate hn hs hZ hψ
    (fun x _ => (abs_of_nonneg (hψB x).1).trans_le (hψB x).2)
    (fun x hx => hψOne x hx.1 (by simpa only [sub_zero] using hx.2.trans (le_max_right 0 B)))
  let K := fixedRankDistributionPrimitive (rank:=rank) hn hs hL.le
  let A := C*(1+L/scale)*Real.exp (-c*d^2)
  have hAt (k : ℕ) : |⟪f k,K (g k)⟫_ℝ| ≤ A*‖f k‖*‖g k‖ := by
    unfold K
    rw [fixedRankDistributionPrimitive_load hn hs hL.le (smoothFixedRank (G k)) (hG k),hF k]
    rw [fixedRankPrimitive_pair_integral hn hL.le (smoothFixedRank (F k)).continuous (smoothFixedRank (G k))]
    exact (hEst n hn V t ht L hL hTime (B₀+4) j (F k).val (G k).val
      (smoothFixedRank (F k)) (smoothFixedRank (G k))
      (fun x hx hFar => hFZero k x (hχZero x hx hFar).eq_of_nhds)
      (fun x hx hFar => hGZero k x (hψZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      scale hs ‖f k‖ (norm_nonneg _) ‖g k‖ (norm_nonneg _) ((hF k).dual hs.le) ((hG k).dual hs.le)).1
  have hLeft : Tendsto (fun k => |⟪f k,K (g k)⟫_ℝ|) atTop (𝓝 |⟪Y,K Z⟫_ℝ|) :=
    (hf.inner ((K.continuous.tendsto Z).comp hg)).abs
  have hRight : Tendsto (fun k => A*‖f k‖*‖g k‖) atTop (𝓝 (A*‖Y‖*‖Z‖)) :=
    (tendsto_const_nhds.mul hf.norm).mul hg.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

end YauGap.Selection
