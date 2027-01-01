module
public import Gap.Recovery.ActualPhaseP31BorelVectorHeat
public import Gap.Core.Transfer.ProjectedHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem rotateTensor_coordinate_norm (j : TensorRotationGroup n)
    (V : Amb n→End n) (x : Amb n) :
    ‖Geometry.tensorCoordinates (rotateTensor j V x)‖=
      ‖Geometry.tensorCoordinates (V ((j:End n) x))‖ := by
  have h := hsSq_rotateTensor j V x
  change ‖Geometry.tensorCoordinates (rotateTensor j V x)‖^2=‖Geometry.tensorCoordinates (V ((j:End n) x))‖^2 at h
  nlinarith only [h,norm_nonneg (Geometry.tensorCoordinates (rotateTensor j V x)), norm_nonneg (Geometry.tensorCoordinates (V ((j:End n) x)))]

theorem actual_tensor_orbit_integrable (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    Integrable (fun g=>rotateTensor g V x) (tensorHeatLaw n hn l.toNNReal) := by
  have hM : Measurable (fun x=>‖Geometry.tensorCoordinates (V x)‖) := ((tensorCoordinatesCLM n).continuous.measurable.comp hV).norm
  refine (integrable_round_heat_orbit hn hl hM hI.norm hx).mono'
    ((measurable_rotateTensor_joint hV).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact ae_of_all _ fun j=>by
    change ‖rotateTensor j V x‖≤‖Geometry.tensorCoordinates (V ((j:End n) x))‖
    rw [←rotateTensor_coordinate_norm j V x]
    exact le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)

theorem actual_tensor_heat_measurable (hn : 0<n) {l : ℝ}
    {V : Amb n→End n} (hV : Measurable V) :
    Measurable (tensorRotationHeat hn l.toNNReal V) := by
  let _ : IsProbabilityMeasure (tensorHeatLaw n hn l.toNNReal) := tensorHeatLaw_probability hn _
  exact (measurable_rotateTensor_joint hV).stronglyMeasurable.integral_prod_left'
    (μ:=tensorHeatLaw n hn l.toNNReal) |>.measurable

theorem actual_tensor_heat_point_norm (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal V x)‖≤
      heatApply (kernel n) l (fun y=>‖Geometry.tensorCoordinates (V y)‖) x := by
  let J := tensorCoordinatesCLM n
  have hM : Measurable (fun x=>‖Geometry.tensorCoordinates (V x)‖) := (J.continuous.measurable.comp hV).norm
  rw [←scalarRotationHeat_eq_heatApply_borel hn hl hM hx]
  change ‖J (∫ j,rotateTensor j V x ∂tensorHeatLaw n hn l.toNNReal)‖≤
    ∫ j,‖J (V ((j:End n) x))‖∂tensorHeatLaw n hn l.toNNReal
  rw [←J.integral_comp_comm (actual_tensor_orbit_integrable hn hl hV hI hx)]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
    (ae_of_all _ fun j=>rotateTensor_coordinate_norm j V x))

theorem actual_tensor_heat_opBound (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n)) :
    ∃ B : ℝ, ∀ᵐ x∂round n,‖tensorRotationHeat hn l.toNNReal V x‖≤B := by
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n)
    (round_heatApply_smooth_integrable hn hl hI.norm).continuous.continuousOn
  refine ⟨B,?_⟩
  filter_upwards [round_support n,hB] with x hx hB
  exact (le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)).trans
    ((actual_tensor_heat_point_norm hn hl hV hI hx).trans ((le_abs_self _).trans hB))

theorem actual_tensor_heat_pair (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) (v : Amb n) :
    ⟪tensorRotationHeat hn l.toNNReal V x v,v⟫_ℝ=
      ∫ j,⟪V ((j:End n) x) ((j:End n) v),(j:End n) v⟫_ℝ∂tensorHeatLaw n hn l.toNNReal := by
  let J := (innerSL ℝ v).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  rw [real_inner_comm]
  change J (∫ j,rotateTensor j V x ∂tensorHeatLaw n hn l.toNNReal)=_
  rw [←J.integral_comp_comm (actual_tensor_orbit_integrable hn hl hV hI hx)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let G := Unitary.linearIsometryEquiv g
  change ⟪v,rotateTensor g V x v⟫_ℝ=_
  rw [rotateTensor_apply]
  change ⟪v,G.symm (V (G x) (G v))⟫_ℝ=⟪V (G x) (G v),G v⟫_ℝ
  rw [←G.inner_map_map,G.apply_symm_apply,real_inner_comm]

theorem actual_vector_heat_pair (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→Amb n} (hY : Measurable Y) (hI : Integrable Y (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) (v : Amb n) :
    ⟪vectorRotationHeat hn l.toNNReal Y x,v⟫_ℝ=
      ∫ j,⟪Y ((j:End n) x),(j:End n) v⟫_ℝ∂tensorHeatLaw n hn l.toNNReal := by
  rw [real_inner_comm]
  change innerSL ℝ v (∫ j,rotateVector j Y x ∂tensorHeatLaw n hn l.toNNReal)=_
  rw [←(innerSL ℝ v).integral_comp_comm (actual_vector_orbit_integrable hn hl hY hI hx)]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let G := Unitary.linearIsometryEquiv g
  change ⟪v,G.symm (Y (G x))⟫_ℝ=⟪Y (G x),G v⟫_ℝ
  rw [←G.inner_map_map,G.apply_symm_apply,real_inner_comm]

end YauGap.Recovery
