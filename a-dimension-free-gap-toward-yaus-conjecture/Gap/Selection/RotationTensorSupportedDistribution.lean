module

public import Gap.Selection.RotationTensorSobolevMultiplier
public import Gap.Selection.RotationTensorHeatDistribution
public import Gap.Selection.MovingHeatSourceMask

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def TensorDistributionSupported {t : ℝ} (Y : tensorSobolevSpace n t) (S : Set (Amb n)) : Prop :=
  ∀ V : SmoothTensorFields n, (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) →
    ⟪Y,tensorSobolevJet n t V⟫_ℝ = 0

def TensorDistributionLoad {t : ℝ} (Y : tensorSobolevSpace n t)
    (F : Amb n → End n) : Prop :=
  ∀ V : SmoothTensorFields n, ⟪Y,tensorSobolevJet n t V⟫_ℝ = roundTensorPair n F V.val

theorem TensorDistributionLoad.dual {t : ℝ} (ht : 0 ≤ t) {Y : tensorSobolevSpace n t}
    {F : Amb n → End n} (hF : TensorDistributionLoad Y F) :
    TensorDualBound t F ‖Y‖ := by
  intro V hV
  let W : SmoothTensorFields n := ⟨V,hV⟩
  change |roundTensorPair n F W.val| ≤ ‖Y‖ * tensorRoundH1 t W.val
  rw [← hF W,← tensorSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem roundTensorPair_mul_transfer (χ : Amb n → ℝ) (F V : Amb n → End n) :
    roundTensorPair n (fun x => χ x • F x) V = roundTensorPair n F (fun x => χ x • V x) := by
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪Geometry.tensorCoordinates (χ x • F x),Geometry.tensorCoordinates (V x)⟫_ℝ =
      ⟪Geometry.tensorCoordinates (F x),Geometry.tensorCoordinates (χ x • V x)⟫_ℝ
    rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]

set_option maxHeartbeats 900000 in
theorem tensorDistribution_approximate (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {S : Set (Amb n)} {Y : tensorSobolevSpace n t} (hY : TensorDistributionSupported Y S)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχB : ∀ x, ‖x‖ = Real.sqrt n → |χ x| ≤ 1)
    (hχOne : ∀ x ∈ S, χ =ᶠ[𝓝 x] fun _ => 1) :
    ∃ F : ℕ → SmoothTensorFields n, ∃ f : ℕ → tensorSobolevSpace n t,
      (∀ k x, χ x = 0 → (F k).val x = 0) ∧
      (∀ k, TensorDistributionLoad (f k) (F k).val) ∧ Tendsto f atTop (𝓝 Y) := by
  let j : SmoothTensorFields n →ₗ[ℝ] tensorSobolevSpace n t := tensorSobolevJet n t
  obtain ⟨P,hP⟩ := tensorSmoothMul_extension hn ht hχ hχB
  have hYχ : ContinuousLinearMap.adjoint P Y = Y := by
    apply denseHilbert_dual_unique (D := SmoothTensorFields n) (H := tensorSobolevSpace n t)
      j (tensorSobolevJet_dense n t)
    intro V
    change ⟪ContinuousLinearMap.adjoint P Y,j V⟫_ℝ = ⟪Y,j V⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left,hP]
    have hN := hY (tensorSmoothMul hχ V + (-1 : ℝ) • V) (by
      intro x hx
      filter_upwards [(hχOne x hx).filter_mono nhdsWithin_le_nhds] with z hz
      change χ z • V.val z + (-1 : ℝ) • V.val z = 0
      rw [show χ z = 1 from hz,one_smul,neg_one_smul ℝ (V.val z),add_neg_cancel])
    change ⟪Y,j (tensorSmoothMul hχ V + (-1 : ℝ) • V)⟫_ℝ = 0 at hN
    rw [j.map_add,map_smul,inner_add_right,real_inner_smul_right Y (j V) (-1)] at hN
    change ⟪Y,j (tensorSmoothMul hχ V)⟫_ℝ = ⟪Y,j V⟫_ℝ
    linarith only [hN]
  obtain ⟨a,ha,hLim⟩ := mem_closure_iff_seq_limit.1 (tensorSobolevJet_dense n t Y)
  have hex (k : ℕ) : ∃ u : SmoothTensorFields n, j u = a k := ha k
  choose U hU using hex
  let F k := tensorSmoothMul hχ (tensorShiftLoad t (U k))
  let f k := ContinuousLinearMap.adjoint P (j (U k))
  refine ⟨F,f,?_,?_,?_⟩
  · intro k x hx
    change χ x • (tensorShiftLoad t (U k)).val x = 0
    rw [hx]
    exact zero_smul ℝ ((tensorShiftLoad t (U k)).val x)
  · intro k V
    change ⟪ContinuousLinearMap.adjoint P (j (U k)),j V⟫_ℝ = roundTensorPair n (F k).val V.val
    rw [ContinuousLinearMap.adjoint_inner_left,hP,tensorSobolevJet_as_load hn ht.le]
    exact (roundTensorPair_mul_transfer χ _ _).symm
  · have hk : (fun k => j (U k)) = a := funext hU
    rw [show f = (ContinuousLinearMap.adjoint P) ∘ a by rw [← hk]; rfl,← hYχ]
    exact ((ContinuousLinearMap.adjoint P).continuous.tendsto Y).comp hLim

end YauGap.Selection
