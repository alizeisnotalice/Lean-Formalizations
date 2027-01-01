module

public import Gap.Selection.RotationTensorPairAdjoint
public import Gap.Recovery.BorelNormalHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ}

/-- The genuine tensor orbit heat paired with bounded Borel sources:
the product measure and actual sphere support suffice, so a weak
charge is not replaced by a smooth one. -/
theorem recovery_tensorPair_heat_expand_bounded (hn : 0<n) (t : NNReal)
    {U V : Amb n→End n} (hU : Measurable U) (hV : Measurable V)
    {B D : ℝ} (hB : ∀ x, ‖x‖=Real.sqrt n→‖Geometry.tensorCoordinates (U x)‖≤B)
    (hD : ∀ x, ‖x‖=Real.sqrt n→‖Geometry.tensorCoordinates (V x)‖≤D) :
    roundTensorPair n U (tensorRotationHeat hn t V)=
      ∫ g,roundTensorPair n U (rotateTensor g V) ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SFinite μ := inferInstance
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let F := fun p : Amb n×TensorRotationGroup n=>⟪J (U p.1),J (rotateTensor p.2 V p.1)⟫_ℝ
  have hRod := measurable_rotateTensor_joint hV
  have hF : Measurable F := (continuous_fst.inner continuous_snd :
      Continuous (fun p : TensorCoordinates n×TensorCoordinates n=>⟪p.1,p.2⟫_ℝ)).measurable.comp
      ((J.continuous.measurable.comp (hU.comp measurable_fst)).prodMk
        (J.continuous.measurable.comp (hRod.comp measurable_swap)))
  have hR (x : Amb n) (hx : ‖x‖=Real.sqrt n) (g : TensorRotationGroup n) :
      ‖J (rotateTensor g V x)‖≤D := by
    have hz : ‖(g:End n) x‖=Real.sqrt n := (Unitary.norm_map g x).trans hx
    have he := hsSq_rotateTensor g V x
    change ‖J (rotateTensor g V x)‖^2=‖J (V ((g:End n) x))‖^2 at he
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans_le (hD _ hz)
  have hi : Integrable F ((round n).prod μ) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (B*D)
    let S := Metric.sphere (0:Amb n) (Real.sqrt (n:ℝ))
    have hS : IsCompact S := isCompact_sphere _ _
    have he : ∀ᵐ p ∂(round n).prod μ, p∈S×ˢ(univ:Set (TensorRotationGroup n)) :=
      (Measure.ae_prod_mem_iff_ae_ae_mem (hS.measurableSet.prod MeasurableSet.univ)).mpr
        ((round_support n).mono fun _ hx=>ae_of_all _ fun g=>⟨mem_sphere_zero_iff_norm.mpr hx,mem_univ g⟩)
    filter_upwards [he] with p hp
    obtain ⟨x,g⟩ := p
    have hx : ‖x‖=Real.sqrt n := mem_sphere_zero_iff_norm.mp hp.1
    change ‖⟪J (U x),J (rotateTensor g V x)⟫_ℝ‖≤B*D
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB x hx) (hR x hx g) (norm_nonneg _) (le_trans (norm_nonneg _) (hB x hx)))
  change roundTensorPair n U (tensorRotationHeat hn t V)=∫ g,∫ x,F (x,g) ∂round n ∂μ
  rw [← integral_integral_swap hi]
  unfold roundTensorPair
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have hI : Integrable (fun g=>rotateTensor g V x) μ := by
    apply Integrable.of_bound (hRod.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable D
    apply ae_of_all
    intro g
    exact (le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)).trans (hR x hx g)
  let L := (innerSL ℝ (J (U x))).comp J
  change L (∫ g,rotateTensor g V x ∂μ)=∫ g,L (rotateTensor g V x) ∂μ
  exact (L.integral_comp_comm hI).symm

/-- Inversion symmetry and sphere invariance give the real heat
self-adjoint identity for both bounded Borel tensor fields. -/
theorem recovery_tensorPair_heat_selfAdjoint_bounded (hn : 0<n) (t : NNReal)
    {U V : Amb n→End n} (hU : Measurable U) (hV : Measurable V)
    {B D : ℝ} (hB : ∀ x, ‖x‖=Real.sqrt n→‖Geometry.tensorCoordinates (U x)‖≤B)
    (hD : ∀ x, ‖x‖=Real.sqrt n→‖Geometry.tensorCoordinates (V x)‖≤D) :
    roundTensorPair n U (tensorRotationHeat hn t V)=roundTensorPair n (tensorRotationHeat hn t U) V := by
  rw [recovery_tensorPair_heat_expand_bounded hn t hU hV hB hD,
    roundTensorPair_comm (tensorRotationHeat hn t U) V,
    recovery_tensorPair_heat_expand_bounded hn t hV hU hD hB]
  have hIm : Measurable (fun g : TensorRotationGroup n=>g⁻¹) := by
    have hc : Continuous (fun g : TensorRotationGroup n=>((g⁻¹:TensorRotationGroup n):End n)) :=
      (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp continuous_subtypeVal
    exact (continuous_induced_rng.mpr hc).measurable
  let I : TensorRotationGroup n ≃ᵐ TensorRotationGroup n := ⟨Equiv.inv _,hIm,hIm⟩
  have hInv : MeasurePreserving I (tensorHeatLaw n hn t) (tensorHeatLaw n hn t) :=
    ⟨I.measurable,rotationHeatProbability_map_inv _ _ _⟩
  let k := fun g : TensorRotationGroup n=>roundTensorPair n V (rotateTensor g U)
  change _=∫ g,k g ∂tensorHeatLaw n hn t
  rw [← hInv.integral_comp' k]
  apply integral_congr_ae
  exact ae_of_all _ fun g=>(roundTensorPair_rotate_all g).trans (roundTensorPair_comm _ _)

end YauGap.Recovery
