module

public import Gap.Selection.RotationTensorDistributionLocalized

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def tensorHeatEndField (hn : 0 < n) (L : ℝ) (U : SmoothTensorFields n) :
    SmoothTensorFields n :=
  ⟨fun x => L • tensorRotationHeat hn (Real.toNNReal L) U.val x,
    (tensorRotationHeat_contDiff hn _ (smoothTensor U)).const_smul L⟩

theorem tensorHeatEndField_pair (hn : 0 < n) (L : ℝ) (U V : SmoothTensorFields n) :
    roundTensorPair n U.val (tensorHeatEndField hn L V).val =
      L*roundTensorPair n U.val (tensorRotationHeat hn (Real.toNNReal L) V.val) := by
  unfold roundTensorPair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪Geometry.tensorCoordinates (U.val x),Geometry.tensorCoordinates
      (L • tensorRotationHeat hn (Real.toNNReal L) V.val x)⟫_ℝ = _
    rw [map_smul,real_inner_smul_right] <;> rfl

theorem tensorHeatEndField_pair_symm (hn : 0 < n) (L : ℝ) (U V : SmoothTensorFields n) :
    roundTensorPair n U.val (tensorHeatEndField hn L V).val =
      roundTensorPair n V.val (tensorHeatEndField hn L U).val := by
  rw [tensorHeatEndField_pair,tensorHeatEndField_pair]
  exact congrArg (L*·) ((roundTensorPair_heat_selfAdjoint_all hn _ (smoothTensor U).continuous (smoothTensor V).continuous).trans
    (roundTensorPair_comm _ _))

set_option maxHeartbeats 900000 in
theorem tensor_endpoint_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ∃ K : tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t,
      ‖K‖ ≤ 4+L/t ∧ ∀ U : SmoothTensorFields n,
      K (tensorSobolevJet n t U) = tensorSobolevJet n t
        (tensorHeatEndField hn L (tensorShiftLoad t U)) := by
  let J := tensorSobolevJet n t
  let P (U : SmoothTensorFields n) := tensorHeatEndField hn L (tensorShiftLoad t U)
  have hSym (U V : SmoothTensorFields n) : ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ := by
    rw [real_inner_comm (J V) (J (P U)),tensorSobolevJet_as_load hn ht.le V (P U),
      tensorSobolevJet_as_load hn ht.le U (P V)]
    exact tensorHeatEndField_pair_symm hn L (tensorShiftLoad t V) (tensorShiftLoad t U)
  let C : ℝ := 4+L/t
  have hC : 0 ≤ C := add_nonneg (by norm_num) (div_nonneg hL.le ht.le)
  have hExt := @dense_symmetric_jet_operator_extension (↥(SmoothTensorFields n)) (↥(tensorSobolevSpace n t))
    (inferInstanceAs (AddCommGroup (SmoothTensorFields n)))
    (inferInstanceAs (Module ℝ (SmoothTensorFields n)))
    (inferInstanceAs (NormedAddCommGroup (tensorSobolevSpace n t)))
    (inferInstanceAs (InnerProductSpace ℝ (tensorSobolevSpace n t)))
    (tensorSobolevSpace_complete n t)
  have hJD : DenseRange J := tensorSobolevJet_dense n t
  refine hExt J hJD (fun U => J (P U)) hC ?_ hSym
  intro U
  have hPair (V : SmoothTensorFields n) :
      |⟪J (P U),J V⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖J V‖ := by
    rw [hSym,tensorSobolevJet_as_load hn ht.le U (P V)]
    change |roundTensorPair n (tensorShiftLoad t U).val
      (tensorHeatEndField hn L (tensorShiftLoad t V)).val| ≤ _
    rw [tensorHeatEndField_pair,abs_mul,abs_of_nonneg hL.le]
    exact tensorHeat_endpoint_dual_bound hn
      (smoothTensor (tensorShiftLoad t U)) (smoothTensor (tensorShiftLoad t V))
      hL ht (norm_nonneg _) (norm_nonneg _) (tensorShiftLoad_dual hn ht.le U)
      (tensorShiftLoad_dual hn ht.le V)
  have hAll (x : tensorSobolevSpace n t) : |⟪J (P U),x⟫_ℝ| ≤ (4+L/t)*‖J U‖*‖x‖ :=
    (tensorSobolevJet_dense n t).induction_on x
      (isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)) hPair
  have h := hAll (J (P U))
  rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at h
  by_cases h₀ : ‖J (P U)‖ = 0
  · rw [h₀]; positivity
  · exact le_of_mul_le_mul_right ((pow_two _).symm.trans_le h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))

set_option maxHeartbeats 800000 in
/-- The bounded heat endpoint (LQ_L) acting on the same genuine Sobolev dual. -/
def tensorDistributionEnd (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t :=
  (tensor_endpoint_distribution_exists hn ht hL).choose

theorem tensorDistributionEnd_norm (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L) :
    ‖tensorDistributionEnd hn ht hL‖ ≤ 4+L/t :=
  (tensor_endpoint_distribution_exists hn ht hL).choose_spec.1

theorem tensorDistributionEnd_eq (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (U : SmoothTensorFields n) :
    tensorDistributionEnd hn ht hL (tensorSobolevJet n t U) = tensorSobolevJet n t
      (tensorHeatEndField hn L (tensorShiftLoad t U)) :=
  (tensor_endpoint_distribution_exists hn ht hL).choose_spec.2 U

set_option maxHeartbeats 800000 in
theorem tensorDistributionEnd_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (Y : tensorSobolevSpace n t) (V : SmoothTensorFields n) :
    ⟪tensorDistributionEnd hn ht hL Y,tensorSobolevJet n t V⟫_ℝ =
      ⟪Y,tensorSobolevJet n t (tensorHeatEndField hn L (tensorShiftLoad t V))⟫_ℝ := by
  let J := tensorSobolevJet n t
  let K := tensorDistributionEnd hn ht hL
  let P U := tensorHeatEndField hn L (tensorShiftLoad t U)
  change ⟪K Y,J V⟫_ℝ = ⟪Y,J (P V)⟫_ℝ
  exact (tensorSobolevJet_dense n t).induction_on Y
    (isClosed_eq (K.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (fun U => by
      change ⟪K (J U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
      have hE : K (J U) = J (P U) := tensorDistributionEnd_eq hn ht hL U
      rw [hE,real_inner_comm (J V) (J (P U)),tensorSobolevJet_as_load hn ht.le V (P U),
        tensorSobolevJet_as_load hn ht.le U (P V)]
      exact tensorHeatEndField_pair_symm hn L (tensorShiftLoad t V) (tensorShiftLoad t U))

set_option maxHeartbeats 650000 in
theorem tensorDistributionEnd_load (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    {Y : tensorSobolevSpace n t} {F : Amb n → End n} (hF : ContDiff ℝ ∞ F)
    (hRep : TensorDistributionLoad Y F) :
    tensorDistributionEnd hn ht hL Y =
      tensorSobolevJet n t (tensorHeatEndField hn L ⟨F,hF⟩) := by
  apply denseHilbert_dual_unique (D := SmoothTensorFields n) (H := tensorSobolevSpace n t)
    (tensorSobolevJet n t) (tensorSobolevJet_dense n t)
  intro V
  rw [tensorDistributionEnd_test,real_inner_comm (tensorSobolevJet n t V),
    tensorSobolevJet_as_load hn ht.le V _,hRep]
  exact tensorHeatEndField_pair_symm hn L ⟨F,hF⟩ (tensorShiftLoad t V)

/-- W12 for genuinely supported rank-three distributions in the closed
Sobolev dual of the actual rotation jets. The source approximation is
strong in the dual norm and enlarges both bands by a fixed width. -/
theorem tensorDistributionEnd_moving_level_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n : ℕ) (hn : 0 < n) (V : MovingHeatLevel n),
    ∀ t > 0, ∀ L, ∀ hL : 0 < L, 2*(t+L) ≤ V.limit →
    ∀ (B j : ℝ) (scale : ℝ) (hs : 0 < scale),
    ∀ Y Z : tensorSobolevSpace n scale,
      TensorDistributionSupported Y {x | ‖x‖ = Real.sqrt n ∧ |V.level t x-j| ≤ B} →
      TensorDistributionSupported Z {x | ‖x‖ = Real.sqrt n ∧ |V.level t x| ≤ B} →
      let d := max 0 (|j|-2*(max 0 B+4)-144*Real.log ((t+L)/t)-2)
      |⟪Y,tensorDistributionEnd hn hs hL Z⟫_ℝ| ≤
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
  let K := tensorDistributionEnd hn hs hL
  let A := C*(1+L/scale)*Real.exp (-c*d^2)
  have hAt (k : ℕ) : |⟪f k,K (g k)⟫_ℝ| ≤ A*‖f k‖*‖g k‖ := by
    unfold K
    rw [tensorDistributionEnd_load hn hs hL (smoothTensor (G k)) (hG k),hF k]
    rw [tensorHeatEndField_pair hn L (F k) (G k),abs_mul,abs_of_nonneg hL.le]
    exact (hEst n hn V t ht L hL hTime (B₀+4) j (F k).val (G k).val
      (smoothTensor (F k)) (smoothTensor (G k))
      (fun x hx hFar => hFZero k x (hχZero x hx hFar).eq_of_nhds)
      (fun x hx hFar => hGZero k x (hψZero x hx (by simpa only [sub_zero] using hFar)).eq_of_nhds)
      scale hs ‖f k‖ (norm_nonneg _) ‖g k‖ (norm_nonneg _) ((hF k).dual hs.le) ((hG k).dual hs.le)).2
  have hLeft : Tendsto (fun k => |⟪f k,K (g k)⟫_ℝ|) atTop (𝓝 |⟪Y,K Z⟫_ℝ|) :=
    (hf.inner ((K.continuous.tendsto Z).comp hg)).abs
  have hRight : Tendsto (fun k => A*‖f k‖*‖g k‖) atTop (𝓝 (A*‖Y‖*‖Z‖)) :=
    (tendsto_const_nhds.mul hf.norm).mul hg.norm
  exact le_of_tendsto_of_tendsto' hLeft hRight hAt

end YauGap.Selection
