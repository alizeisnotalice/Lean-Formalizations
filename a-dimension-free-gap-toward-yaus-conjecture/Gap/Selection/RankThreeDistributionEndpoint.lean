module

public import Gap.Selection.RankThreeDistributionLocalized

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def rankThreeHeatEndField (hn : 0 < n) (L : ℝ) (U : SmoothRankThreeFields n) :
    SmoothRankThreeFields n :=
  ⟨fun x => L • rankThreeRotationHeat hn (Real.toNNReal L) U.val x,
    (rankThreeRotationHeat_contDiff hn _ (smoothRankThree U)).const_smul L⟩

theorem rankThreeHeatEndField_pair (hn : 0 < n) (L : ℝ) (U V : SmoothRankThreeFields n) :
    roundRankThreePair n U.val (rankThreeHeatEndField hn L V).val =
      L*roundRankThreePair n U.val (rankThreeRotationHeat hn (Real.toNNReal L) V.val) := by
  unfold roundRankThreePair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => real_inner_smul_right _ _ _

theorem rankThreeHeatEndField_pair_symm (hn : 0 < n) (L : ℝ) (U V : SmoothRankThreeFields n) :
    roundRankThreePair n U.val (rankThreeHeatEndField hn L V).val =
      roundRankThreePair n V.val (rankThreeHeatEndField hn L U).val := by
  rw [rankThreeHeatEndField_pair,rankThreeHeatEndField_pair]
  exact congrArg (L*·) ((roundRankThreePair_heat_selfAdjoint hn _ (smoothRankThree U) (smoothRankThree V)).trans
    (roundRankThreePair_comm _ _))

theorem rankThree_endpoint_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ∃ K : rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n t,
      ‖K‖ ≤ 4+L/t ∧ ∀ U : SmoothRankThreeFields n,
      K (rankThreeSobolevJet n t U) = rankThreeSobolevJet n t
        (rankThreeHeatEndField hn L (rankThreeShiftLoad t U)) := by
  let J := rankThreeSobolevJet n t
  let P (U : SmoothRankThreeFields n) := rankThreeHeatEndField hn L (rankThreeShiftLoad t U)
  have hSym (U V : SmoothRankThreeFields n) : ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ := by
    rw [real_inner_comm (J V) (J (P U)),rankThreeSobolevJet_as_load hn ht.le V (P U),
      rankThreeSobolevJet_as_load hn ht.le U (P V)]
    exact rankThreeHeatEndField_pair_symm hn L (rankThreeShiftLoad t V) (rankThreeShiftLoad t U)
  refine dense_symmetric_jet_operator_extension J (rankThreeSobolevJet_dense n t) (fun U => J (P U))
    (by positivity) ?_ hSym
  intro U
  have hPair (V : SmoothRankThreeFields n) :
      |⟪J (P U),J V⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖J V‖ := by
    rw [hSym,rankThreeSobolevJet_as_load hn ht.le U (P V)]
    change |roundRankThreePair n (rankThreeShiftLoad t U).val
      (rankThreeHeatEndField hn L (rankThreeShiftLoad t V)).val| ≤ _
    rw [rankThreeHeatEndField_pair,abs_mul,abs_of_nonneg hL.le]
    exact rankThreeHeat_endpoint_dual_bound hn
      (smoothRankThree (rankThreeShiftLoad t U)) (smoothRankThree (rankThreeShiftLoad t V))
      hL ht (norm_nonneg _) (norm_nonneg _) (rankThreeShiftLoad_dual hn ht.le U)
      (rankThreeShiftLoad_dual hn ht.le V)
  have hAll (x : rankThreeSobolevSpace n t) : |⟪J (P U),x⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖x‖ :=
    (rankThreeSobolevJet_dense n t).induction_on x
      (isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)) hPair
  have h := hAll (J (P U))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases h₀ : ‖J (P U)‖ = 0
  · rw [h₀]; positivity
  · exact le_of_mul_le_mul_right ((pow_two _).symm.trans_le h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))

/-- The bounded heat endpoint (LQ_L) acting on the same genuine Sobolev dual. -/
def rankThreeDistributionEnd (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    rankThreeSobolevSpace n t →L[ℝ] rankThreeSobolevSpace n t :=
  (rankThree_endpoint_distribution_exists hn ht hL).choose

theorem rankThreeDistributionEnd_norm (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ‖rankThreeDistributionEnd hn ht hL‖ ≤ 4+L/t :=
  (rankThree_endpoint_distribution_exists hn ht hL).choose_spec.1

theorem rankThreeDistributionEnd_eq (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (U : SmoothRankThreeFields n) :
    rankThreeDistributionEnd hn ht hL (rankThreeSobolevJet n t U) = rankThreeSobolevJet n t
      (rankThreeHeatEndField hn L (rankThreeShiftLoad t U)) :=
  (rankThree_endpoint_distribution_exists hn ht hL).choose_spec.2 U

theorem rankThreeDistributionEnd_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (Y : rankThreeSobolevSpace n t) (V : SmoothRankThreeFields n) :
    ⟪rankThreeDistributionEnd hn ht hL Y,rankThreeSobolevJet n t V⟫_ℝ =
      ⟪Y,rankThreeSobolevJet n t (rankThreeHeatEndField hn L (rankThreeShiftLoad t V))⟫_ℝ := by
  let J := rankThreeSobolevJet n t
  let K := rankThreeDistributionEnd hn ht hL
  let P U := rankThreeHeatEndField hn L (rankThreeShiftLoad t U)
  change ⟪K Y,J V⟫_ℝ = ⟪Y,J (P V)⟫_ℝ
  exact (rankThreeSobolevJet_dense n t).induction_on Y
    (isClosed_eq (K.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (fun U => by
      change ⟪K (J U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
      have hE : K (J U) = J (P U) := rankThreeDistributionEnd_eq hn ht hL U
      rw [hE,real_inner_comm (J V) (J (P U)),rankThreeSobolevJet_as_load hn ht.le V (P U),
        rankThreeSobolevJet_as_load hn ht.le U (P V)]
      exact rankThreeHeatEndField_pair_symm hn L (rankThreeShiftLoad t V) (rankThreeShiftLoad t U))

theorem rankThreeDistributionEnd_load (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {Y : rankThreeSobolevSpace n t} {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F)
    (hRep : RankThreeDistributionLoad Y F) :
    rankThreeDistributionEnd hn ht hL Y =
      rankThreeSobolevJet n t (rankThreeHeatEndField hn L ⟨F,hF⟩) := by
  apply denseHilbert_dual_unique (rankThreeSobolevJet n t) (rankThreeSobolevJet_dense n t)
  intro V
  rw [rankThreeDistributionEnd_test,real_inner_comm (rankThreeSobolevJet n t V),
    rankThreeSobolevJet_as_load hn ht.le V _,hRep]
  exact rankThreeHeatEndField_pair_symm hn L ⟨F,hF⟩ (rankThreeShiftLoad t V)

/-- W12 for genuinely supported rank-three distributions in the closed
Sobolev dual of the actual rotation jets. The source approximation is
strong in the dual norm and enlarges both bands by a fixed width. -/
theorem rankThreeDistributionEnd_moving_level_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : rankThreeSobolevSpace n scale,
      RankThreeDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      RankThreeDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,rankThreeDistributionEnd hn hs hL Z⟫_ℝ| ≤
        C*(1+L/scale)*Real.exp (-c*d^2)*‖Y‖*‖Z‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := rankThreeHeat_moving_level_band
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hTime B j scale hs Y Z hY hZ d
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have htU : 2*t ≤ V.limit := by linarith only [hL,hTime]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.source_mask ht htU hB₀ j
  obtain ⟨ψ,hψ,hψB,hψOne,hψZero⟩ := V.source_mask ht htU hB₀ 0
  obtain ⟨F,f,hFZero,hF,hf⟩ := rankThreeDistribution_approximate hn hs hY hχ
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
    (fun x hx => hχOne x hx.1 (hx.2.trans (le_max_right _ _)))
  obtain ⟨G,g,hGZero,hG,hg⟩ := rankThreeDistribution_approximate hn hs hZ hψ
    (fun x _ => (abs_of_nonneg (hψB x).1).trans_le (hψB x).2)
    (fun x hx => hψOne x hx.1 (by simpa only [sub_zero] using hx.2.trans (le_max_right 0 B)))
  let K := rankThreeDistributionEnd hn hs hL
  let A := C*(1+L/scale)*Real.exp (-c*d^2)
  have hAt (k : ℕ) : |⟪f k,K (g k)⟫_ℝ| ≤ A*‖f k‖*‖g k‖ := by
    unfold K
    rw [rankThreeDistributionEnd_load hn hs hL (smoothRankThree (G k)) (hG k),hF k]
    rw [rankThreeHeatEndField_pair hn L (F k) (G k),abs_mul,abs_of_nonneg hL.le]
    exact (hEst n hn V t ht L hL hTime (B₀+4) j (F k).val (G k).val
      (smoothRankThree (F k)) (smoothRankThree (G k))
      (fun x hx hFar => hFZero k x (hχZero x hx hFar).eq_of_nhds)
      (fun x hx hFar => hGZero k x (hψZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      scale hs ‖f k‖ (norm_nonneg _) ‖g k‖ (norm_nonneg _) ((hF k).dual hs.le) ((hG k).dual hs.le)).2
  have hLeft : Tendsto (fun k => |⟪f k,K (g k)⟫_ℝ|) atTop (𝓝 |⟪Y,K Z⟫_ℝ|) :=
    (hf.inner ((K.continuous.tendsto Z).comp hg)).abs
  have hRight : Tendsto (fun k => A*‖f k‖*‖g k‖) atTop (𝓝 (A*‖Y‖*‖Z‖)) :=
    (tendsto_const_nhds.mul hf.norm).mul hg.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

end YauGap.Selection
