module

public import Gap.Selection.RotationTensorSupportedDistribution
public import Gap.Selection.RotationTensorLevelBand

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

set_option maxHeartbeats 650000 in
theorem tensorDistributionPrimitive_load (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    {Y : tensorSobolevSpace n t} {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    (hRep : TensorDistributionLoad Y F) :
    tensorDistributionPrimitive hn ht hL Y =
      tensorSobolevJet n t ⟨tensorHeatPrimitive hn L F,
        tensorHeatPrimitive_smooth hn hL hF⟩ := by
  apply denseHilbert_dual_unique (D := SmoothTensorFields n) (H := tensorSobolevSpace n t)
    (tensorSobolevJet n t) (tensorSobolevJet_dense n t)
  intro V
  rw [tensorDistributionPrimitive_test,real_inner_comm (tensorSobolevJet n t V),
    tensorSobolevJet_as_load hn ht.le V _,hRep]
  exact tensor_primitive_pair_symm hn hL hF (smoothTensor (tensorShiftLoad t V))

set_option maxHeartbeats 800000 in
/-- W12 for genuinely supported rank-three distributions in the closed
Sobolev dual of the actual rotation jets. The source approximation is
strong in the dual norm and enlarges both bands by a fixed width. -/
theorem tensorDistributionPrimitive_moving_level_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : tensorSobolevSpace n scale,
      TensorDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      TensorDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,tensorDistributionPrimitive hn hs hL.le Z⟫_ℝ| ≤
        C*(1+L/scale)*Real.exp (-c*d^2)*‖Y‖*‖Z‖ := by
  obtain ⟨C,c,hC,hc,hEst⟩ := tensorHeat_moving_level_band
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn V t ht L hL hTime B j scale hs Y Z hY hZ d
  let B₀ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have htU : 2*t ≤ V.limit := by linarith only [hL,hTime]
  obtain ⟨χ,hχ,hχB,hχOne,hχZero⟩ := V.source_mask ht htU hB₀ j
  obtain ⟨ψ,hψ,hψB,hψOne,hψZero⟩ := V.source_mask ht htU hB₀ 0
  obtain ⟨F,f,hFZero,hF,hf⟩ := tensorDistribution_approximate hn hs hY hχ
    (fun x _ => (abs_of_nonneg (hχB x).1).trans_le (hχB x).2)
    (fun x hx => hχOne x hx.1 (hx.2.trans (le_max_right _ _)))
  obtain ⟨G,g,hGZero,hG,hg⟩ := tensorDistribution_approximate hn hs hZ hψ
    (fun x _ => (abs_of_nonneg (hψB x).1).trans_le (hψB x).2)
    (fun x hx => hψOne x hx.1 (by simpa only [sub_zero] using hx.2.trans (le_max_right 0 B)))
  let K := tensorDistributionPrimitive hn hs hL.le
  let A := C*(1+L/scale)*Real.exp (-c*d^2)
  have hAt (k : ℕ) : |⟪f k,K (g k)⟫_ℝ| ≤ A*‖f k‖*‖g k‖ := by
    unfold K
    rw [tensorDistributionPrimitive_load hn hs hL.le (smoothTensor (G k)) (hG k),hF k]
    rw [tensorPrimitive_pair_integral hn hL.le (smoothTensor (F k)).continuous (smoothTensor (G k))]
    exact (hEst n hn V t ht L hL hTime (B₀+4) j (F k).val (G k).val
      (smoothTensor (F k)) (smoothTensor (G k))
      (fun x hx hFar => hFZero k x (hχZero x hx hFar).eq_of_nhds)
      (fun x hx hFar => hGZero k x (hψZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      scale hs ‖f k‖ (norm_nonneg _) ‖g k‖ (norm_nonneg _) ((hF k).dual hs.le) ((hG k).dual hs.le)).1
  have hLeft : Tendsto (fun k => |⟪f k,K (g k)⟫_ℝ|) atTop (𝓝 |⟪Y,K Z⟫_ℝ|) :=
    (hf.inner ((K.continuous.tendsto Z).comp hg)).abs
  have hRight : Tendsto (fun k => A*‖f k‖*‖g k‖) atTop (𝓝 (A*‖Y‖*‖Z‖)) :=
    (tendsto_const_nhds.mul hf.norm).mul hg.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

end YauGap.Selection
