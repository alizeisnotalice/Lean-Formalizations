module

public import Gap.Angular.ChargeTensorAdjoint
public import Gap.Geometry.TensorLieGreen

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

theorem roundTensorPair_rotate_all (g : TensorRotationGroup n) {U V : Amb n → End n} :
    roundTensorPair n U (rotateTensor g V) = roundTensorPair n (rotateTensor g⁻¹ U) V := by
  let f x := ⟪Geometry.tensorCoordinates (rotateTensor g⁻¹ U x),Geometry.tensorCoordinates (V x)⟫_ℝ
  have hMP := measurePreserving_unitary_round g
  change _ = ∫ x,f x ∂round n
  let G := Unitary.linearIsometryEquiv g
  rw [← hMP.integral_comp G.toHomeomorph.measurableEmbedding f]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have h := tensorCoordinates_rotate_inner g (rotateTensor g⁻¹ U) V x
    have hOne : rotateTensor g (rotateTensor g⁻¹ U) x = U x := by
      rw [rotateTensor_comp,inv_mul_cancel]
      simp [rotateTensor]
    rwa [hOne] at h

theorem roundTensorPair_heat_selfAdjoint_all (hn : 0 < n) (t : NNReal) {U V : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V) :
    roundTensorPair n U (tensorRotationHeat hn t V) =
      roundTensorPair n (tensorRotationHeat hn t U) V := by
  rw [roundTensorPair_heat_expand hn t hU hV,
    roundTensorPair_comm (tensorRotationHeat hn t U) V,roundTensorPair_heat_expand hn t hV hU]
  have hIm : Measurable (fun g : TensorRotationGroup n => g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n => ((g⁻¹ : TensorRotationGroup n) : End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : TensorRotationGroup n ≃ᵐ TensorRotationGroup n := ⟨Equiv.inv _,hIm,hIm⟩
  have hInv : MeasurePreserving I (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨I.measurable,rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n => roundTensorPair n V (rotateTensor g U)
  change _ = ∫ g,k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g => (roundTensorPair_rotate_all g).trans (roundTensorPair_comm _ _)

end YauGap.Selection
