module
public import GapChallenge.Shards.Part16


/- Original independently audited shadow block: GapChallenge.Selection.RotationTensorDistributionEndpoint -/
section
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

end YauGap.Selection

end
end
