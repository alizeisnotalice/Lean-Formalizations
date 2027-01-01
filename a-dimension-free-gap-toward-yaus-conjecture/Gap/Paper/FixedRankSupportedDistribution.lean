module

public import Gap.Paper.FixedRankSobolevMultiplier
public import Gap.Paper.FixedRankHeatDistribution
public import Gap.Selection.MovingHeatSourceMask

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n rank : ℕ}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 140000

def FixedRankDistributionSupported {t : ℝ} (Y : fixedRankSobolevSpace n rank t) (S : Set (Amb n)) : Prop :=
  ∀ V : SmoothFixedRankFields n rank, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
    ⟪Y,fixedRankSobolevJet n rank t V⟫_ℝ = 0

def FixedRankDistributionLoad {t : ℝ} (Y : fixedRankSobolevSpace n rank t)
    (F : Amb n → FixedRank n rank) : Prop :=
  ∀ V : SmoothFixedRankFields n rank, ⟪Y,fixedRankSobolevJet n rank t V⟫_ℝ = roundFixedRankPair n F V.val

theorem FixedRankDistributionLoad.dual {t : ℝ} (ht : 0 ≤ t) {Y : fixedRankSobolevSpace n rank t}
    {F : Amb n → FixedRank n rank} (hF : FixedRankDistributionLoad Y F) :
    FixedRankDualBound t F ‖Y‖ := by
  intro V hV
  let W : SmoothFixedRankFields n rank := ⟨V,hV⟩
  change |roundFixedRankPair n F W.val| ≤ ‖Y‖ * fixedRankRoundH1 t W.val
  rw [← hF W,← fixedRankSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem roundFixedRankPair_mul_transfer (χ : Amb n → ℝ) (F V : Amb n → FixedRank n rank) :
    roundFixedRankPair n (fun x => χ x • F x) V = roundFixedRankPair n F (fun x => χ x • V x) := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪χ x • F x,V x⟫_ℝ = ⟪F x,χ x • V x⟫_ℝ
    rw [real_inner_smul_left,real_inner_smul_right]

theorem fixedRankDistribution_approximate (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {S : Set (Amb n)} {Y : fixedRankSobolevSpace n rank t} (hY : FixedRankDistributionSupported Y S)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχOne : ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ F : ℕ → SmoothFixedRankFields n rank, ∃ f : ℕ → fixedRankSobolevSpace n rank t,
      (∀ k x, χ x = 0 → (F k).val x = 0) ∧
      (∀ k, FixedRankDistributionLoad (f k) (F k).val) ∧ Tendsto f atTop (𝓝 Y) := by
  let j := fixedRankSobolevJet n rank t
  obtain ⟨P,hP⟩ := fixedRankSmoothMul_extension hn ht hχ hχB
  have hYχ : ContinuousLinearMap.adjoint P Y = Y := by
    apply denseHilbert_dual_unique j (fixedRankSobolevJet_dense n rank t)
    intro V
    change ⟪ContinuousLinearMap.adjoint P Y,j V⟫_ℝ = ⟪Y,j V⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,hP]
    have hN := hY (fixedRankSmoothMul hχ V - V) (by
      intro x hx
      filter_upwards [(hχOne x hx).filter_mono nhdsWithin_le_nhds] with z hz
      change χ z • V.val z - V.val z = 0
      rw [show χ z = 1 from hz,one_smul,sub_self])
    change ⟪Y,j (fixedRankSmoothMul hχ V - V)⟫_ℝ = 0 at hN
    rw [map_sub,inner_sub_right,sub_eq_zero] at hN
    exact hN
  obtain ⟨a,ha,hLim⟩ := mem_closure_iff_seq_limit.1 (fixedRankSobolevJet_dense n rank t Y)
  choose U hU using ha
  let F k := fixedRankSmoothMul hχ (fixedRankShiftLoad t (U k))
  let f k := ContinuousLinearMap.adjoint P (j (U k))
  refine ⟨F,f,?_,?_,?_⟩
  · intro k x hx
    change χ x • (fixedRankShiftLoad t (U k)).val x = 0
    rw [hx,zero_smul]
  · intro k V
    change ⟪ContinuousLinearMap.adjoint P (j (U k)),j V⟫_ℝ = roundFixedRankPair n (F k).val V.val
    rw [ContinuousLinearMap.adjoint_inner_left,hP,fixedRankSobolevJet_as_load hn ht.le]
    exact (roundFixedRankPair_mul_transfer χ _ _).symm
  · have hk : (fun k => j (U k)) = a := funext hU
    rw [show f = (ContinuousLinearMap.adjoint P) ∘ a by rw [← hk]; rfl,← hYχ]
    exact ((ContinuousLinearMap.adjoint P).continuous.tendsto Y).comp hLim

end YauGap.Selection
