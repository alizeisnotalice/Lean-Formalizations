module

public import Gap.Angular.LocalHeatCorrection
public import Gap.Angular.TensorHeatForm
public import Gap.Geometry.TensorLieGreen

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_tensor_casimir_pair_selfAdjoint (hn : 0 < n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    roundTensorPair n (tensorCasimirField V) W = roundTensorPair n V (tensorCasimirField W) := by
  rw [roundTensorPair_comm V (tensorCasimirField W)]
  unfold roundTensorPair
  rw [round_tensor_casimir_green hn hV hW,round_tensor_casimir_green hn hW hV]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact integral_congr_ae (ae_of_all _ fun _ ↦ real_inner_comm _ _)

theorem tensorLieDerivative_add_field (K : End n) {V W : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    tensorLieDerivative K (V+W) = tensorLieDerivative K V+tensorLieDerivative K W := by
  funext x
  have hD := fderiv_add (hV.differentiable (by simp) x) (hW.differentiable (by simp) x)
  unfold tensorLieDerivative
  rw [hD]
  ext1 z
  change (fderiv ℝ V x (K x) z + fderiv ℝ W x (K x) z) +
    (V x (K z) + W x (K z)) - K (V x z+W x z) =
      (fderiv ℝ V x (K x) z + V x (K z)-K (V x z))+
      (fderiv ℝ W x (K x) z + W x (K z)-K (W x z))
  rw [map_add]
  abel

theorem tensorCasimirField_add (V W : Amb n → End n)
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    tensorCasimirField (V+W) = tensorCasimirField V+tensorCasimirField W := by
  funext x
  unfold tensorCasimirField
  dsimp only [Pi.add_apply]
  simp_rw [tensorLieDerivative_add_field _ hV hW,
    tensorLieDerivative_add_field _ (tensorLieDerivative_contDiff _ hV) (tensorLieDerivative_contDiff _ hW),
    Pi.add_apply,Finset.sum_add_distrib,smul_add]

theorem continuous_tensorCurvatureEnergy {V : Amb n → End n} (hV : Continuous V) :
    Continuous (tensorCurvatureEnergy V) := by
  have ht : Continuous (roundTensorTrace V) := by
    unfold roundTensorTrace
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp hV
  exact (((continuous_hsSq.comp hV).const_mul _).sub (ht.pow 2)).div_const _

/-- The exact quadratic form of the real rotation generator in the
half-curl, divergence, and trace-free energy normalization. -/
theorem round_tensor_casimir_exact_energy (hn : 0 < n) {W : Amb n → End n}
    (hW : ContDiff ℝ ∞ W) (hTan : TangentRoundTensor W)
    (hSym : ∀ x, ‖x‖ = Real.sqrt n → ∀ u v, ⟪u,W x v⟫_ℝ = ⟪v,W x u⟫_ℝ) :
    -roundTensorPair n W (tensorCasimirField W) =
      (∫ x, roundTensorHalfCurlSq W x ∂round n) + (∫ x, ‖divTensor W x‖^2 ∂round n) +
        ∫ x, tensorCurvatureEnergy W x ∂round n := by
  have hVol := isotropic_round_stress hn
  have hMass : Integrable (fun x ↦ hsSq (W x)) (round n) :=
    hVol.integrable (continuous_hsSq.comp hW.continuous)
  have hTrace : Continuous (roundTensorTrace W) := by
    unfold roundTensorTrace
    simp_rw [← Hodge.traceCLM_apply]
    exact (Hodge.traceCLM n).continuous.comp hW.continuous
  have hTraceI : Integrable (fun x ↦ (roundTensorTrace W x)^2) (round n) := hVol.integrable (hTrace.pow 2)
  have hCurr : (∫ x, tensorCurvatureEnergy W x ∂round n) =
      (((n : ℝ)+1) / n)*(∫ x, hsSq (W x) ∂round n) -
        (n : ℝ)⁻¹*(∫ x, (roundTensorTrace W x)^2 ∂round n) := by
    rw [← integral_const_mul,← integral_const_mul]
    rw [← integral_sub (hMass.const_mul _) (hTraceI.const_mul _)]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by unfold roundTensorTrace tensorCurvatureEnergy; ring
  have hR := round_tensor_curl_div_bochner hn hW hTan
    (fun x hx a b ↦ (real_inner_comm _ _).trans (hSym x hx b a))
  change (∫ x, roundTensorHalfCurlSq W x ∂round n) + (∫ x, ‖divTensor W x‖^2 ∂round n) =
    (∫ x, roundTensorCovEnergy W x ∂round n) +
      (((n : ℝ)+1)/n)*(∫ x,hsSq (W x) ∂round n) -
      (n : ℝ)⁻¹*(∫ x,(roundTensorTrace W x)^2 ∂round n) at hR
  rw [tensorCasimir_pair_round hn hW hTan hSym]
  linarith only [hR,hCurr]

end YauGap.Geometry
