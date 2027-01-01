module

public import Gap.Recovery.BorelDetectorRotation
public import Gap.Recovery.ChargeNormalHeatBudget
public import Gap.Angular.RotationScalarHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Moving Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

/-- The physical Borel orbit disintegration, evaluated by integration
against the kernel measure rather than by a smooth representative. -/
theorem scalarRotationHeat_eq_heatApply_borel (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {f : Amb n → ℝ} (hf : Measurable f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    scalarRotationHeat hn l.toNNReal f x = heatApply (kernel n) l f x := by
  let ν := tensorHeatLaw n hn l.toNNReal
  let p := fun j : TensorRotationGroup n => (j : End n) x
  have hp : Measurable p := (continuous_subtypeVal.clm_apply continuous_const).measurable
  have hLaw : ν.map p = kernelMeasure n l x := roundRotationHeat_pushforward hn hl hx
  have he := integral_map (μ := ν) hp.aemeasurable (hf.aestronglyMeasurable (μ := ν.map p))
  change (∫ j,f (p j) ∂ν) = _
  rw [← he,hLaw,kernelMeasure,heatApply,ite_eq_right hl.ne']
  rw [integral_withDensity_eq_integral_toReal_smul
    (kernel_slice hn hl x).continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae ((round_support n).mono fun y hy => by
    change (ENNReal.ofReal (kernel n l x y)).toReal • f y = kernel n l x y*f y
    rw [ENNReal.toReal_ofReal (kernel_positive hn hl hx hy).le,smul_eq_mul])

/-- A bounded Borel normal charge yields the true tensor orbit average,
with the scalar heat as its exact trace. -/
theorem tensorRotationHeat_normalCharge_borel (hn : 0 < n) {l : ℝ} (hl : 0 < l)
    {ρ g : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A) (hg : Measurable g)
    {B : ℝ} (hB : ∀ x,‖x‖ = Real.sqrt n → |ρ x*g x| ≤ B) :
    let S := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
    Measurable S ∧
      (∀ x,‖x‖ = Real.sqrt n → ‖S x‖ ≤ B) ∧
      (∀ x,‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (S x).toLinearMap =
        heatApply (kernel n) l (fun y => ρ y*g y) x) := by
  let P := normalChargeTensor ρ A g
  let ν := tensorHeatLaw n hn l.toNNReal
  let _ : IsProbabilityMeasure ν := tensorHeatLaw_probability hn _
  let _ : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  have hP : Measurable P :=
    (h.1.continuous.measurable.mul hg).smul (continuous_complement h.2.1.continuous).measurable
  have hRot := measurable_rotateTensor_joint hP
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) (j : TensorRotationGroup n) : ‖rotateTensor j P x‖ ≤ B := by
    have hy : ‖(j : End n) x‖ = Real.sqrt n := (Unitary.norm_map j x).trans hx
    apply le_trans _ (hB ((j : End n) x) hy)
    apply le_of_sq_le_sq _ (abs_nonneg _)
    refine (round_opNorm_sq_le_hsSq _).trans ?_
    rw [hsSq_rotateTensor]
    change hsSq ((ρ ((j : End n) x)*g ((j : End n) x)) • complement A ((j : End n) x)) ≤ _
    rw [hsSq,map_smul,norm_smul,mul_pow,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hy (h.2.2.2 _ hy).2.1)
  have hS : Measurable (tensorRotationHeat hn l.toNNReal P) := by
    change Measurable (fun x => ∫ j,rotateTensor j P x ∂ν)
    exact (hRot.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  refine ⟨hS,?_,?_⟩
  · intro x hx
    change ‖∫ j,rotateTensor j P x ∂ν‖ ≤ B
    refine (norm_integral_le_integral_norm _).trans ?_
    have hi : Integrable (fun j => ‖rotateTensor j P x‖) ν :=
      Integrable.of_bound ((hRot.comp (measurable_id.prodMk measurable_const)).norm.aestronglyMeasurable) B
        (ae_of_all _ fun j => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hBound x hx j)
    exact (integral_mono hi (integrable_const B) (hBound x hx)).trans_eq (by simp)
  · intro x hx
    let T := traceFiber n
    have hI : Integrable (fun j => rotateTensor j P x) ν :=
      Integrable.of_bound (hRot.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
        (ae_of_all _ fun j => hBound x hx j)
    change T (∫ j,rotateTensor j P x ∂ν) = _
    rw [← T.integral_comp_comm hI,← scalarRotationHeat_eq_heatApply_borel hn hl (f := fun y => ρ y*g y) (h.1.continuous.measurable.mul hg) hx]
    apply integral_congr_ae
    exact ae_of_all _ fun j => by
      have hy := (Unitary.norm_map j x).trans hx
      change LinearMap.trace ℝ (Amb n) (rotateTensor j P x).toLinearMap = ρ ((j : End n) x)*g ((j : End n) x)
      rw [rotateTensor_trace]
      unfold P normalChargeTensor
      rw [ContinuousLinearMap.toLinearMap_smul,map_smul,trace_complement hn hy (h.2.2.2 _ hy).2.1,smul_eq_mul,mul_one]

end YauGap.Recovery
