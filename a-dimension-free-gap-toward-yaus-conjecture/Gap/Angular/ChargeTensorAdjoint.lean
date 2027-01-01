module

public import Gap.Angular.CorrectedChargePairings
public import Gap.Angular.RotationHeatSymmetry
public import Gap.Geometry.TensorHeatSemigroup

open MeasureTheory Filter Set InnerProductSpace Metric
open scoped ContDiff InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

theorem rotateTensor_symmetric (g : TensorRotationGroup n) {V : Amb n → End n} {x : Amb n}
    (hV : ∀ u v, ⟪V ((g : End n) x) u,v⟫_ℝ = ⟪u,V ((g : End n) x) v⟫_ℝ)
    (u v : Amb n) : ⟪rotateTensor g V x u,v⟫_ℝ = ⟪u,rotateTensor g V x v⟫_ℝ := by
  calc
    _ = ⟪v,rotateTensor g V x u⟫_ℝ := real_inner_comm _ _
    _ = ⟪(g : End n) v,V ((g : End n) x) ((g : End n) u)⟫_ℝ := rotateTensor_pair g V x v u
    _ = ⟪(g : End n) u,V ((g : End n) x) ((g : End n) v)⟫_ℝ :=
      (real_inner_comm _ _).trans (hV _ _)
    _ = _ := (rotateTensor_pair g V x u v).symm

theorem rotateTensor_inner (g : TensorRotationGroup n) (U V : Amb n → End n) (x : Amb n)
    (hV : ∀ u v, ⟪V ((g : End n) x) u,v⟫_ℝ = ⟪u,V ((g : End n) x) v⟫_ℝ) :
    ⟪tensorCoordinates (rotateTensor g U x),tensorCoordinates (rotateTensor g V x)⟫_ℝ =
      ⟪tensorCoordinates (U ((g : End n) x)),tensorCoordinates (V ((g : End n) x))⟫_ℝ := by
  rw [tensor_inner_eq_trace _ _ (rotateTensor_symmetric g hV),tensor_inner_eq_trace _ _ hV]
  have hComp : (rotateTensor g V x).comp (rotateTensor g U x) =
      rotateTensor g (fun z ↦ (V z).comp (U z)) x := by
    unfold rotateTensor
    change (((star g : End n) * V ((g : End n) x)) * (g : End n)) *
        (((star g : End n) * U ((g : End n) x)) * (g : End n)) = _
    calc
      _ = (star g : End n) * V ((g : End n) x) *
          ((g : End n) * (star g : End n)) * U ((g : End n) x) * (g : End n) := by
        simp only [mul_assoc]
      _ = _ := by rw [Unitary.mul_star_self_of_mem g.prop,mul_one]; rfl
  rw [hComp,rotateTensor_trace]

theorem roundTensorPair_rotate (g : TensorRotationGroup n) {U V : Amb n → End n}
    (hV : ∀ z, ‖z‖ = Real.sqrt n → ∀ u v, ⟪V z u,v⟫_ℝ = ⟪u,V z v⟫_ℝ) (hU : Continuous U)
    (hCV : Continuous V) :
    roundTensorPair n U (rotateTensor g V) = roundTensorPair n (rotateTensor g⁻¹ U) V := by
  let f x := ⟪tensorCoordinates (rotateTensor g⁻¹ U x),tensorCoordinates (V x)⟫_ℝ
  have hf : Continuous f := by
    apply continuous_tensorPair _ hCV
    exact continuous_rotateTensor_joint hU |>.comp (continuous_const.prodMk continuous_id)
  have hMP := measurePreserving_unitary_round g
  change _ = ∫ x, f x ∂round n
  let G := Unitary.linearIsometryEquiv g
  rw [← hMP.integral_comp G.toHomeomorph.measurableEmbedding f]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hs := hV ((g : End n) x) (by rwa [Unitary.norm_map])
  have hi := rotateTensor_inner g (rotateTensor g⁻¹ U) V x hs
  have hOne : rotateTensor g (rotateTensor g⁻¹ U) x = U x := by
    rw [rotateTensor_comp,inv_mul_cancel]
    simp [rotateTensor]
  rw [hOne] at hi
  exact hi

theorem roundTensorPair_heat_expand (hn : 0 < n) (t : NNReal) {U V : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V) :
    roundTensorPair n U (tensorRotationHeat hn t V) =
      ∫ g, roundTensorPair n U (rotateTensor g V) ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let F := fun p : Amb n × TensorRotationGroup n =>
    ⟪tensorCoordinates (U p.1),tensorCoordinates (rotateTensor p.2 V p.1)⟫_ℝ
  have hL : Continuous (tensorCoordinates : End n → TensorCoordinates n) :=
    LinearMap.continuous_of_finiteDimensional tensorCoordinates
  have hF : Continuous F := (hL.comp (hU.comp continuous_fst)).inner
    (hL.comp ((continuous_rotateTensor_joint hV).comp continuous_swap))
  let S := sphere (0 : Amb n) (Real.sqrt (n : ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have he : ∀ᵐ p ∂(round n).prod μ, p ∈ S ×ˢ (univ : Set (TensorRotationGroup n)) :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
      ((round_support n).mono fun _ hx => ae_of_all _ fun g => ⟨mem_sphere_zero_iff_norm.mpr hx, mem_univ g⟩)
  have hi := hF.continuousOn.integrableOn_compact (μ := (round n).prod μ)
    (hS.prod isCompact_univ)
  rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem he] at hi
  change roundTensorPair n U (tensorRotationHeat hn t V) = ∫ g, ∫ x, F (x,g) ∂round n ∂μ
  rw [← integral_integral_swap hi]
  unfold roundTensorPair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let L := (innerSL ℝ (tensorCoordinates (U x))).comp tensorCoordinates.toContinuousLinearMap
  change L (∫ g, rotateTensor g V x ∂μ) = ∫ g, L (rotateTensor g V x) ∂μ
  exact (L.integral_comp_comm (rotateTensor_integrable hn t hV x)).symm

/-- Self-adjointness of the actual tensor heat on the round probability
sphere. The proof uses the volume invariance and inversion symmetry of the
genuine rotation average. -/
theorem roundTensorPair_heat_selfAdjoint (hn : 0 < n) (t : NNReal) {U V : Amb n → End n}
    (hU : Continuous U) (hV : Continuous V)
    (hSymV : ∀ z, ‖z‖ = Real.sqrt n → ∀ u v, ⟪V z u,v⟫_ℝ = ⟪u,V z v⟫_ℝ) :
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
    ⟨I.measurable, rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n ↦ roundTensorPair n V (rotateTensor g U)
  change _ = ∫ g, k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g ↦ (roundTensorPair_rotate g hSymV hU hV).trans (roundTensorPair_comm _ _)

end YauGap.Geometry
