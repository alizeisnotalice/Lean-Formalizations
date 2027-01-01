module

public import Gap.Recovery.WeakNormalHeatBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

/-- At a positive time the pointwise law of the actual round rotation can
integrate any Borel round-integrable source, including unbounded sources. -/
theorem integrable_round_heat_orbit (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Measurable f) (hi : Integrable f (round n))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Integrable (fun j : TensorRotationGroup n => f ((j : End n) x)) (tensorHeatLaw n hn t.toNNReal) := by
  let ν := tensorHeatLaw n hn t.toNNReal
  let p := fun j : TensorRotationGroup n => (j : End n) x
  have hp : Measurable p := (continuous_subtypeVal.clm_apply continuous_const).measurable
  apply (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).1
  have hlaw : ν.map p = kernelMeasure n t x := roundRotationHeat_pushforward hn ht hx
  rw [hlaw,kernelMeasure,
    integrable_withDensity_iff_integrable_smul' (kernel_slice hn ht x).continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hI := integrable_smul_of_continuousOn_compact_support
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))
    ((round_support n).mono fun z hz => mem_sphere_zero_iff_norm.2 hz)
    (kernel_slice hn ht x).continuous.continuousOn hi
  exact hI.congr ((round_support n).mono fun y hy => by
    change f y • kernel n t x y = (ENNReal.ofReal (kernel n t x y)).toReal • f y
    rw [ENNReal.toReal_ofReal (kernel_positive hn ht hx hy).le,smul_eq_mul,smul_eq_mul,mul_comm])

theorem weighted_integrable_of_mul_round_integrable {ρ g : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hi : Integrable (fun x => ρ x*g x) (round n)) :
    Integrable g (weighted ρ) := by
  unfold weighted
  rw [integrable_withDensity_iff_integrable_smul' h.1.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact hi.congr ((round_support n).mono fun x hx => by
    change ρ x*g x = (ENNReal.ofReal (ρ x)).toReal • g x
    rw [ENNReal.toReal_ofReal (h.2.2.2 x hx).1.le,smul_eq_mul])

theorem normalChargeTensor_memLp_of_source {ρ g : Amb n → ℝ} (hn : 0 < n)
    {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hG : MemLp (fun x => ρ x*g x) 2 (round n)) :
    MemLp (normalChargeTensor ρ A g) 2 (round n) := by
  refine hG.mono ((h.1.continuous.measurable.mul hg).smul
    (continuous_complement h.2.1.continuous).measurable).aestronglyMeasurable ?_
  filter_upwards [round_support n] with x hx
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine (round_opNorm_sq_le_hsSq _).trans ?_
  change hsSq ((ρ x*g x) • complement A x) ≤ _
  rw [hsSq,map_smul,norm_smul,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hx (h.2.2.2 x hx).2.1)

set_option maxHeartbeats 900000 in
/-- Positive-time normal heat bounds and exact trace for an integrable Borel
source. Pointwise orbit integrability follows from its real heat kernel. -/
theorem normalCharge_rotation_heat_integrable (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hi : Integrable (fun y => ρ y*g y) (round n)) :
    let P := normalChargeTensor ρ A g
    let S := tensorRotationHeat hn t.toNNReal P
    Measurable S ∧
      (∀ x,‖x‖ = Real.sqrt n → ‖Geometry.tensorCoordinates (S x)‖ ≤
        heatApply (kernel n) t (fun y => ρ y*|g y|) x) ∧
      (∀ x,‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (S x).toLinearMap =
        heatApply (kernel n) t (fun y => ρ y*g y) x) := by
  let P := normalChargeTensor ρ A g
  let S := tensorRotationHeat hn t.toNNReal P
  let μ := tensorHeatLaw n hn t.toNNReal
  let _ : IsProbabilityMeasure μ := tensorHeatLaw_probability hn _
  let _ : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let F := fun y => ρ y*|g y|
  have hFm : Measurable F := h.1.continuous.measurable.mul (continuous_abs.measurable.comp hg)
  have hFi : Integrable F (round n) := hi.norm.congr ((round_support n).mono fun y hy => by
    change ‖ρ y*g y‖ = ρ y*|g y|
    rw [norm_mul,Real.norm_of_nonneg (h.2.2.2 y hy).1.le,Real.norm_eq_abs])
  have hPm : Measurable P :=
    (h.1.continuous.measurable.mul hg).smul (continuous_complement h.2.1.continuous).measurable
  have hR := measurable_rotateTensor_joint hPm
  have hS : Measurable S := hR.stronglyMeasurable.integral_prod_left' (μ := μ) |>.measurable
  have hI (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      Integrable (fun j => rotateTensor j P x) μ := by
    have hP₁ := integrable_round_heat_orbit hn ht hFm hFi hx
    refine hP₁.mono' (hR.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    exact ae_of_all _ fun j => (weak_normal_charge_orbit_norm_le hn h hx (g := g) j).1.trans
      (weak_normal_charge_orbit_norm_le hn h hx (g := g) j).2
  refine ⟨hS,?_,?_⟩
  · intro x hx
    let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
    change ‖J (∫ j,rotateTensor j P x ∂μ)‖ ≤ _
    rw [← J.integral_comp_comm (hI x hx),← scalarRotationHeat_eq_heatApply_borel hn ht hFm hx]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono ((J.integrable_comp (hI x hx)).norm)
        (integrable_round_heat_orbit hn ht hFm hFi hx)
        (fun j => (weak_normal_charge_orbit_norm_le hn h hx (g := g) j).2))
  · intro x hx
    let T := traceFiber n
    change T (∫ j,rotateTensor j P x ∂μ) = _
    rw [← T.integral_comp_comm (hI x hx),← scalarRotationHeat_eq_heatApply_borel hn ht
      (f := fun y => ρ y*g y) (h.1.continuous.measurable.mul hg) hx]
    apply integral_congr_ae
    exact ae_of_all _ fun j => by
      have hy : ‖(j : End n) x‖ = Real.sqrt n := (Unitary.norm_map j x).trans hx
      change LinearMap.trace ℝ (Amb n) (rotateTensor j P x).toLinearMap = ρ ((j : End n) x)*g ((j : End n) x)
      rw [rotateTensor_trace]
      unfold P normalChargeTensor
      rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_complement hn hy (h.2.2.2 _ hy).2.1,smul_eq_mul,mul_one]

/-- The real tensor heat is locally volume-square-integrable even when
the Borel charge has no pointwise bound. -/
theorem normalCharge_rotation_heat_memLp (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    (hi : Integrable (fun y => ρ y*g y) (round n)) :
    MemLp (tensorRotationHeat hn t.toNNReal (normalChargeTensor ρ A g)) 2 (round n) := by
  let F := fun y => ρ y*|g y|
  have hf : Integrable F (round n) := hi.norm.congr ((round_support n).mono fun y hy => by
    change ‖ρ y*g y‖ = ρ y*|g y|
    rw [norm_mul,Real.norm_of_nonneg (h.2.2.2 y hy).1.le,Real.norm_eq_abs])
  have hP := normalCharge_rotation_heat_integrable hn ht h hg hi
  have hP₂ := memLp_roundSupport (round_support n)
    (round_heatApply_smooth_integrable hn ht hf).continuous
  refine hP₂.mono hP.1.aestronglyMeasurable ?_
  filter_upwards [round_support n] with x hx
  exact (le_of_sq_le_sq (round_opNorm_sq_le_hsSq _) (norm_nonneg _)).trans
    ((hP.2.1 x hx).trans (le_abs_self _))

end YauGap.Recovery
