module
public import Gap.Recovery.ActualPhaseP31BorelTensorHeat

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem actual_tensor_heat_memLp (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n)) :
    MemLp (fun x=>Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal V x)) 2 (round n) := by
  apply (memLp_roundSupport (round_support n)
    (round_heatApply_smooth_integrable hn hl hI.norm).continuous).mono
      ((tensorCoordinatesCLM n).continuous.measurable.comp (actual_tensor_heat_measurable hn hV)).aestronglyMeasurable
  filter_upwards [round_support n] with x hx
  exact (actual_tensor_heat_point_norm hn hl hV hI hx).trans (le_abs_self _)

theorem actual_tensor_heat_L2_cost (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V : Amb n→End n} (hV : Measurable V)
    (hL : MemLp (fun x=>Geometry.tensorCoordinates (V x)) 2 (round n)) :
    (∫ x,‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal V x)‖^2∂round n)≤
      ∫ x,‖Geometry.tensorCoordinates (V x)‖^2∂round n := by
  let f := fun x=>‖Geometry.tensorCoordinates (V x)‖
  let L := roundHeatL2At hn l (hL.norm.toLp f)
  have hV' := actual_tensor_heat_memLp hn hl hV (hL.integrable (by norm_num))
  have hC : (∫ x,‖Geometry.tensorCoordinates (tensorRotationHeat hn l.toNNReal V x)‖^2∂round n)≤‖L‖^2 := by
    rw [hilbert_Lp_normSq]
    apply integral_mono_ae (hV'.integrable_norm_pow (p:=2) (by norm_num))
      ((Lp.memLp L).integrable_norm_pow (p:=2) (by norm_num))
    filter_upwards [round_support n,roundHeatAt_ae_heatApply hn hl hL.norm] with x hx hLx
    refine pow_le_pow_left₀ (norm_nonneg _) ((actual_tensor_heat_point_norm hn hl hV
      (hL.integrable (by norm_num)) hx).trans ?_) 2
    rw [show L x=heatApply (kernel n) l f x from hLx]
    exact le_abs_self _
  have hB := pow_le_pow_left₀ (norm_nonneg _) (roundHeatOperator_norm_apply_le (actual_heat_kernel hn) l (hL.norm.toLp f)) 2
  refine hC.trans (hB.trans_eq ?_)
  rw [hilbert_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [hL.norm.coeFn_toLp] with x hx
  change ‖hL.norm.toLp f x‖^2=‖Geometry.tensorCoordinates (V x)‖^2
  rw [hx,Real.norm_of_nonneg (norm_nonneg _)]

theorem actual_tensor_heat_sub (hn : 0<n) {l : ℝ} (hl : 0<l)
    {V U : Amb n→End n} (hV : Measurable V) (hU : Measurable U)
    (hI : Integrable (fun x=>Geometry.tensorCoordinates (V x)) (round n))
    (hJ : Integrable (fun x=>Geometry.tensorCoordinates (U x)) (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    tensorRotationHeat hn l.toNNReal (V-U) x=
      tensorRotationHeat hn l.toNNReal V x-tensorRotationHeat hn l.toNNReal U x := by
  unfold tensorRotationHeat
  have he (j : TensorRotationGroup n) :
      rotateTensor j (V-U) x=rotateTensor j V x-rotateTensor j U x := by
    change (star j:End n)*(V ((j:End n) x)-U ((j:End n) x))*(j:End n)=
      (star j:End n)*V ((j:End n) x)*(j:End n)-(star j:End n)*U ((j:End n) x)*(j:End n)
    rw [mul_sub,sub_mul]
  simp_rw [he]
  exact integral_sub (actual_tensor_orbit_integrable hn hl hV hI hx)
    (actual_tensor_orbit_integrable hn hl hU hJ hx)

theorem actual_tensor_heat_scalar_metric (hn : 0<n) {l : ℝ} (hl : 0<l)
    {f : Amb n→ℝ} (hf : Measurable f) (hi : Integrable f (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    tensorRotationHeat hn l.toNNReal (fun y=>f y • proj y) x=
      scalarRotationHeat hn l.toNNReal f x • proj x := by
  let ν:=tensorHeatLaw n hn l.toNNReal
  unfold tensorRotationHeat scalarRotationHeat
  have he (j : TensorRotationGroup n) :
      rotateTensor j (fun y=>f y • proj y) x= f ((j:End n) x) • proj x :=
    rotateTensor_scalar_metric j f x
  simp_rw [he]
  exact integral_smul_const _ _

end YauGap.Recovery
