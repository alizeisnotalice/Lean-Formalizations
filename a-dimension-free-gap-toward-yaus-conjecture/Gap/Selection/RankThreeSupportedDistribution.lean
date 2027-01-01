module

public import Gap.Selection.RankThreeSobolevMultiplier
public import Gap.Selection.RankThreeHeatDistribution
public import Gap.Selection.MovingHeatSourceMask

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def RankThreeDistributionSupported {t : ℝ} (Y : rankThreeSobolevSpace n t) (S : Set (Amb n)) : Prop :=
  ∀ V : SmoothRankThreeFields n, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
    ⟪Y,rankThreeSobolevJet n t V⟫_ℝ = 0

def RankThreeDistributionLoad {t : ℝ} (Y : rankThreeSobolevSpace n t)
    (F : Amb n → RankThree n) : Prop :=
  ∀ V : SmoothRankThreeFields n, ⟪Y,rankThreeSobolevJet n t V⟫_ℝ = roundRankThreePair n F V.val

theorem RankThreeDistributionLoad.dual {t : ℝ} (ht : 0 ≤ t) {Y : rankThreeSobolevSpace n t}
    {F : Amb n → RankThree n} (hF : RankThreeDistributionLoad Y F) :
    RankThreeDualBound t F ‖Y‖ := by
  intro V hV
  let W : SmoothRankThreeFields n := ⟨V,hV⟩
  change |roundRankThreePair n F W.val| ≤ ‖Y‖ * rankThreeRoundH1 t W.val
  rw [← hF W,← rankThreeSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem roundRankThreePair_mul_transfer (χ : Amb n → ℝ) (F V : Amb n → RankThree n) :
    roundRankThreePair n (fun x => χ x • F x) V = roundRankThreePair n F (fun x => χ x • V x) := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪χ x • F x,V x⟫_ℝ = ⟪F x,χ x • V x⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]

theorem rankThreeDistribution_approximate (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {S : Set (Amb n)} {Y : rankThreeSobolevSpace n t} (hY : RankThreeDistributionSupported Y S)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχOne : ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ F : ℕ → SmoothRankThreeFields n, ∃ f : ℕ → rankThreeSobolevSpace n t,
      (∀ k x, χ x = 0 → (F k).val x = 0) ∧
      (∀ k, RankThreeDistributionLoad (f k) (F k).val) ∧ Tendsto f atTop (𝓝 Y) := by
  let j := rankThreeSobolevJet n t
  obtain ⟨P,hP⟩ := rankThreeSmoothMul_extension hn ht hχ hχB
  have hYχ : ContinuousLinearMap.adjoint P Y = Y := by
    apply denseHilbert_dual_unique j (rankThreeSobolevJet_dense n t)
    intro V
    change ⟪ContinuousLinearMap.adjoint P Y,j V⟫_ℝ = ⟪Y,j V⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,hP]
    have hN := hY (rankThreeSmoothMul hχ V - V) (by
      intro x hx
      filter_upwards [(hχOne x hx).filter_mono nhdsWithin_le_nhds] with z hz
      change χ z • V.val z - V.val z = 0
      rw [show χ z = 1 from hz,one_smul,sub_self])
    change ⟪Y,j (rankThreeSmoothMul hχ V - V)⟫_ℝ = 0 at hN
    rw [map_sub,inner_sub_right,sub_eq_zero] at hN
    exact hN
  obtain ⟨a,ha,hLim⟩ := mem_closure_iff_seq_limit.1 (rankThreeSobolevJet_dense n t Y)
  choose U hU using ha
  let F k := rankThreeSmoothMul hχ (rankThreeShiftLoad t (U k))
  let f k := ContinuousLinearMap.adjoint P (j (U k))
  refine ⟨F,f,?_,?_,?_⟩
  · intro k x hx
    change χ x • (rankThreeShiftLoad t (U k)).val x = 0
    rw [hx,zero_smul]
  · intro k V
    change ⟪ContinuousLinearMap.adjoint P (j (U k)),j V⟫_ℝ = roundRankThreePair n (F k).val V.val
    rw [ContinuousLinearMap.adjoint_inner_left,hP,rankThreeSobolevJet_as_load hn ht.le]
    exact (roundRankThreePair_mul_transfer χ _ _).symm
  · have hk : (fun k => j (U k)) = a := funext hU
    rw [show f = (ContinuousLinearMap.adjoint P) ∘ a by rw [← hk]; rfl,← hYχ]
    exact ((ContinuousLinearMap.adjoint P).continuous.tendsto Y).comp hLim

end YauGap.Selection
