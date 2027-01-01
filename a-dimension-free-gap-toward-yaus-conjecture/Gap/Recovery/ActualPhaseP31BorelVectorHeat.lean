module
public import Gap.Recovery.ActualRecoveryNormalHeatClosure
public import Gap.Core.Transfer.Rotation

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ}

theorem measurable_rotateVector_joint {Y : Amb n→Amb n} (hY : Measurable Y) :
    Measurable (fun p : TensorRotationGroup n × Amb n=>rotateVector p.1 Y p.2) := by
  have hG : Continuous (fun p : TensorRotationGroup n × Amb n=>(p.1:End n)) :=
    continuous_subtypeVal.comp continuous_fst
  have hS : Continuous (fun p : TensorRotationGroup n × Amb n=>(star p.1:End n)) :=
    (ContinuousLinearMap.adjoint : End n≃ₗᵢ[ℝ]End n).continuous.comp hG
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    (hS.measurable.prodMk (hY.comp (hG.clm_apply continuous_snd).measurable))

theorem rotateVector_norm (g : TensorRotationGroup n) (Y : Amb n→Amb n) (x : Amb n) :
    ‖rotateVector g Y x‖=‖Y ((g:End n) x)‖ := by
  exact Unitary.norm_map (star g) _

theorem actual_vector_orbit_integrable (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→Amb n} (hY : Measurable Y) (hI : Integrable Y (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    Integrable (fun g=>rotateVector g Y x) (tensorHeatLaw n hn l.toNNReal) := by
  refine (integrable_round_heat_orbit hn hl hY.norm hI.norm hx).mono'
    ((measurable_rotateVector_joint hY).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact ae_of_all _ fun j=>by rw [rotateVector_norm]

theorem actual_vector_heat_measurable (hn : 0<n) {l : ℝ}
    {Y : Amb n→Amb n} (hY : Measurable Y) :
    Measurable (vectorRotationHeat hn l.toNNReal Y) := by
  let _ : IsProbabilityMeasure (tensorHeatLaw n hn l.toNNReal) := tensorHeatLaw_probability hn _
  exact (measurable_rotateVector_joint hY).stronglyMeasurable.integral_prod_left'
    (μ:=tensorHeatLaw n hn l.toNNReal) |>.measurable

theorem actual_vector_heat_point_norm (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→Amb n} (hY : Measurable Y) (hI : Integrable Y (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    ‖vectorRotationHeat hn l.toNNReal Y x‖≤heatApply (kernel n) l (fun y=>‖Y y‖) x := by
  rw [← scalarRotationHeat_eq_heatApply_borel hn hl hY.norm hx]
  change ‖∫ j,rotateVector j Y x ∂tensorHeatLaw n hn l.toNNReal‖≤
    ∫ j,‖Y ((j:End n) x)‖∂tensorHeatLaw n hn l.toNNReal
  simpa only [rotateVector_norm] using
    (norm_integral_le_integral_norm (fun j=>rotateVector j Y x) :
      ‖∫ j,rotateVector j Y x ∂tensorHeatLaw n hn l.toNNReal‖≤
        ∫ j,‖rotateVector j Y x‖∂tensorHeatLaw n hn l.toNNReal)

theorem actual_vector_heat_memLp (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→Amb n} (hY : Measurable Y) (hI : Integrable Y (round n)) :
    MemLp (vectorRotationHeat hn l.toNNReal Y) 2 (round n) := by
  apply (memLp_roundSupport (round_support n)
    (round_heatApply_smooth_integrable hn hl hI.norm).continuous).mono
      (actual_vector_heat_measurable hn hY).aestronglyMeasurable
  filter_upwards [round_support n] with x hx
  exact (actual_vector_heat_point_norm hn hl hY hI hx).trans (le_abs_self _)

theorem actual_vector_heat_L2_cost (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y : Amb n→Amb n} (hY : Measurable Y) (hL : MemLp Y 2 (round n)) :
    (∫ x,‖vectorRotationHeat hn l.toNNReal Y x‖^2∂round n)≤∫ x,‖Y x‖^2∂round n := by
  let f := fun x=>‖Y x‖
  let L := roundHeatL2At hn l (hL.norm.toLp f)
  have hV := actual_vector_heat_memLp hn hl hY (hL.integrable (by norm_num))
  have hC : (∫ x,‖vectorRotationHeat hn l.toNNReal Y x‖^2∂round n)≤‖L‖^2 := by
    rw [hilbert_Lp_normSq]
    apply integral_mono_ae (hV.integrable_norm_pow (p:=2) (by norm_num))
      ((Lp.memLp L).integrable_norm_pow (p:=2) (by norm_num))
    filter_upwards [round_support n,roundHeatAt_ae_heatApply hn hl hL.norm] with x hx hLx
    refine pow_le_pow_left₀ (norm_nonneg _) ((actual_vector_heat_point_norm hn hl hY
      (hL.integrable (by norm_num)) hx).trans ?_) 2
    rw [show L x=heatApply (kernel n) l f x from hLx]
    exact le_abs_self _
  have hB := pow_le_pow_left₀ (norm_nonneg _) (roundHeatOperator_norm_apply_le (actual_heat_kernel hn) l (hL.norm.toLp f)) 2
  refine hC.trans (hB.trans_eq ?_)
  rw [hilbert_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [hL.norm.coeFn_toLp] with x hx
  change ‖hL.norm.toLp f x‖^2=‖Y x‖^2
  rw [hx,Real.norm_of_nonneg (norm_nonneg _)]

theorem actual_vector_heat_sub (hn : 0<n) {l : ℝ} (hl : 0<l)
    {Y Z : Amb n→Amb n} (hY : Measurable Y) (hZ : Measurable Z)
    (hI : Integrable Y (round n)) (hJ : Integrable Z (round n))
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    vectorRotationHeat hn l.toNNReal (Y-Z) x=
      vectorRotationHeat hn l.toNNReal Y x-vectorRotationHeat hn l.toNNReal Z x := by
  unfold vectorRotationHeat
  have he (j : TensorRotationGroup n) :
      rotateVector j (Y-Z) x=rotateVector j Y x-rotateVector j Z x := by
    unfold rotateVector
    exact map_sub _ _ _
  simp_rw [he]
  exact integral_sub (actual_vector_orbit_integrable hn hl hY hI hx)
    (actual_vector_orbit_integrable hn hl hZ hJ hx)

end YauGap.Recovery
