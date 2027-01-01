module

public import Gap.Selection.RotationTensorScaledJetSpace
public import Gap.Selection.DenseJetOperator

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal Interval

namespace YauGap.Selection

open YauGap.Geometry YauGap.Moving YauGap.Recovery

variable {n : ℕ}

def tensorShiftLoad (t : ℝ) (U : SmoothTensorFields n) : SmoothTensorFields n :=
  ⟨tensorJetTest t (fun _ => 1) U.val,tensorJetTest_smooth t contDiff_const (smoothTensor U)⟩

theorem tensorShiftLoad_dual (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (U : SmoothTensorFields n) :
    TensorDualBound t (tensorShiftLoad t U).val ‖tensorSobolevJet n t U‖ := by
  intro V hV
  let W : SmoothTensorFields n := ⟨V,hV⟩
  change |roundTensorPair n (tensorJetTest t (fun _ => 1) U.val) W.val| ≤
    ‖tensorSobolevJet n t U‖ * tensorRoundH1 t W.val
  rw [← tensorSobolevJet_as_load hn ht U W,← tensorSobolevJet_norm ht W]
  exact abs_real_inner_le_norm _ _

theorem tensor_primitive_pair_symm (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {F G : Amb n → End n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    roundTensorPair n F (tensorHeatPrimitive hn L G) =
      roundTensorPair n G (tensorHeatPrimitive hn L F) := by
  rw [tensorPrimitive_pair_integral hn hL hF.continuous hG,
    tensorPrimitive_pair_integral hn hL hG.continuous hF]
  apply intervalIntegral.integral_congr
  intro l _
  change roundTensorPair n F (tensorRotationHeat hn (Real.toNNReal l) G) =
    roundTensorPair n G (tensorRotationHeat hn (Real.toNNReal l) F)
  exact (roundTensorPair_heat_selfAdjoint_all hn _ hF.continuous hG.continuous).trans (roundTensorPair_comm _ _)

set_option maxHeartbeats 900000 in
theorem tensor_primitive_distribution_exists (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ∃ K : tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t,
      ‖K‖ ≤ 2+L/t ∧ ∀ U : SmoothTensorFields n,
      K (tensorSobolevJet n t U) = tensorSobolevJet n t
        ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
          tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩ := by
  let J := tensorSobolevJet n t
  let P (U : SmoothTensorFields n) : SmoothTensorFields n :=
    ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
      tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩
  let C : ℝ := 2+L/t
  have hC : 0 ≤ C := add_nonneg (by norm_num) (div_nonneg hL ht.le)
  have hExt := @dense_symmetric_jet_operator_extension (↥(SmoothTensorFields n)) (↥(tensorSobolevSpace n t))
    (inferInstanceAs (AddCommGroup (SmoothTensorFields n)))
    (inferInstanceAs (Module ℝ (SmoothTensorFields n)))
    (inferInstanceAs (NormedAddCommGroup (tensorSobolevSpace n t)))
    (inferInstanceAs (InnerProductSpace ℝ (tensorSobolevSpace n t)))
    (tensorSobolevSpace_complete n t)
  have hJD : DenseRange J := tensorSobolevJet_dense n t
  refine hExt J hJD (fun U => J (P U)) hC ?_ ?_
  · intro U
    rw [tensorSobolevJet_norm ht.le (P U)]
    exact tensorHeatPrimitive_dual_to_H1 hn (smoothTensor (tensorShiftLoad t U)) hL ht
      (norm_nonneg _) (tensorShiftLoad_dual hn ht.le U)
  · intro U V
    change ⟪J (P U),J V⟫_ℝ = ⟪J U,J (P V)⟫_ℝ
    rw [real_inner_comm (J V) (J (P U)),tensorSobolevJet_as_load hn ht.le V (P U),
      tensorSobolevJet_as_load hn ht.le U (P V)]
    exact tensor_primitive_pair_symm hn hL (smoothTensor (tensorShiftLoad t V))
      (smoothTensor (tensorShiftLoad t U))

/-- Actual primitive of the physical heat acting on the Sobolev-dual
distribution represented by a Riesz vector at scale `t`. -/
def tensorDistributionPrimitive (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    tensorSobolevSpace n t →L[ℝ] tensorSobolevSpace n t :=
  (tensor_primitive_distribution_exists hn ht hL).choose

theorem tensorDistributionPrimitive_norm (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) :
    ‖tensorDistributionPrimitive hn ht hL‖ ≤ 2+L/t :=
  (tensor_primitive_distribution_exists hn ht hL).choose_spec.1

theorem tensorDistributionPrimitive_eq (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (U : SmoothTensorFields n) :
    tensorDistributionPrimitive hn ht hL (tensorSobolevJet n t U) = tensorSobolevJet n t
      ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
        tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩ :=
  (tensor_primitive_distribution_exists hn ht hL).choose_spec.2 U

theorem tensorDistributionPrimitive_test (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (Y : tensorSobolevSpace n t) (V : SmoothTensorFields n) :
    ⟪tensorDistributionPrimitive hn ht hL Y,tensorSobolevJet n t V⟫_ℝ =
      ⟪Y,tensorSobolevJet n t
        ⟨tensorHeatPrimitive hn L (tensorShiftLoad t V).val,tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t V))⟩⟫_ℝ := by
  let J := tensorSobolevJet n t
  let K := tensorDistributionPrimitive hn ht hL
  let Jv := J ⟨tensorHeatPrimitive hn L (tensorShiftLoad t V).val,
    tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t V))⟩
  change ⟪K Y,J V⟫_ℝ = ⟪Y,Jv⟫_ℝ
  exact (tensorSobolevJet_dense n t).induction_on Y
    (isClosed_eq (K.continuous.inner continuous_const) (continuous_id.inner continuous_const)) (fun U => by
      change ⟪K (J U),J V⟫_ℝ = ⟪J U,Jv⟫_ℝ
      have he := tensorDistributionPrimitive_eq hn ht hL U
      change K (J U) = _ at he
      rw [he]
      let PU : SmoothTensorFields n := ⟨tensorHeatPrimitive hn L (tensorShiftLoad t U).val,
        tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t U))⟩
      let PV : SmoothTensorFields n := ⟨tensorHeatPrimitive hn L (tensorShiftLoad t V).val,
        tensorHeatPrimitive_smooth hn hL (smoothTensor (tensorShiftLoad t V))⟩
      change ⟪J PU,J V⟫_ℝ = ⟪J U,J PV⟫_ℝ
      rw [real_inner_comm (J V) (J PU),tensorSobolevJet_as_load hn ht.le V PU,
        tensorSobolevJet_as_load hn ht.le U PV]
      exact tensor_primitive_pair_symm hn hL (smoothTensor (tensorShiftLoad t V)) (smoothTensor (tensorShiftLoad t U)))

end YauGap.Selection
