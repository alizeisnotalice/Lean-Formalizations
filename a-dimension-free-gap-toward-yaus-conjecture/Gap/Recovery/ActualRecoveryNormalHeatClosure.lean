module

public import Gap.Recovery.ActualRecoveryWeakHessianPair
public import Gap.Recovery.IntegrableRecoveryTensor
public import Gap.Angular.WeakCorrectedCurlInput

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Heat
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Pointwise orbit integrability of the actual Borel normal tensor. -/
theorem recovery_normal_orbit_integrable (hn : 0<n)
    (pair : SmoothPair ρ A) {g : Amb n→ℝ} (hg : Measurable g)
    (hi : Integrable (fun x=>ρ x*g x) (round n)) {l : ℝ} (hl : 0<l)
    {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    Integrable (fun j=>rotateTensor j (normalChargeTensor ρ A g) x)
      (tensorHeatLaw n hn l.toNNReal) := by
  let F := fun y=>ρ y*|g y|
  have hFm : Measurable F := pair.1.continuous.measurable.mul (continuous_abs.measurable.comp hg)
  have hFi : Integrable F (round n) := hi.norm.congr ((round_support n).mono fun y hy=>by
    change ‖ρ y*g y‖=ρ y*|g y|
    rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 y hy).1.le,Real.norm_eq_abs])
  have hPm : Measurable (normalChargeTensor ρ A g) :=
    (pair.1.continuous.measurable.mul hg).smul (continuous_complement pair.2.1.continuous).measurable
  have hJ := integrable_round_heat_orbit hn hl hFm hFi hx
  refine hJ.mono' ((measurable_rotateTensor_joint hPm).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
  exact ae_of_all _ fun j=>(weak_normal_charge_orbit_norm_le hn pair hx (g:=g) j).1.trans
    (weak_normal_charge_orbit_norm_le hn pair hx (g:=g) j).2

theorem recovery_normal_heat_sub (hn : 0<n) (pair : SmoothPair ρ A)
    {g f : Amb n→ℝ} (hg : Measurable g) (hf : Measurable f)
    (hI : Integrable (fun x=>ρ x*g x) (round n)) (hF : Integrable (fun x=>ρ x*f x) (round n))
    {l : ℝ} (hl : 0<l) {x : Amb n} (hx : ‖x‖=Real.sqrt n) :
    tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A (g-f)) x=
      tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g) x-
      tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A f) x := by
  let μ := tensorHeatLaw n hn l.toNNReal
  have he (j : TensorRotationGroup n) :
      rotateTensor j (normalChargeTensor ρ A (g-f)) x=
        rotateTensor j (normalChargeTensor ρ A g) x-rotateTensor j (normalChargeTensor ρ A f) x := by
    apply ContinuousLinearMap.ext
    intro v
    change rotateTensor j (normalChargeTensor ρ A (g-f)) x v=rotateTensor j (normalChargeTensor ρ A g) x v-rotateTensor j (normalChargeTensor ρ A f) x v
    rw [rotateTensor_apply,rotateTensor_apply,rotateTensor_apply]
    unfold normalChargeTensor
    let y := (j:End n) x
    let w := complement A y ((j:End n) v)
    change (star j : End n) ((ρ y*(g y-f y)) • w)=
      (star j : End n) ((ρ y*g y) • w)-(star j : End n) ((ρ y*f y) • w)
    rw [mul_sub,sub_smul,map_sub]
  change (∫ j,rotateTensor j (normalChargeTensor ρ A (g-f)) x ∂μ)=
    (∫ j,rotateTensor j (normalChargeTensor ρ A g) x ∂μ)-
    (∫ j,rotateTensor j (normalChargeTensor ρ A f) x ∂μ)
  simp_rw [he]
  exact integral_sub (recovery_normal_orbit_integrable hn pair hg hI hl hx)
    (recovery_normal_orbit_integrable hn pair hf hF hl hx)

/-- The true bounded or unbounded Borel normal rotation heat is
contractive by the original scalar heat on the signed density. -/
theorem recovery_normal_heat_L2_cost (hn : 0<n) (pair : SmoothPair ρ A)
    {g : Amb n→ℝ} (hg : Measurable g) (hG : MemLp (fun x=>ρ x*g x) 2 (round n))
    {l : ℝ} (hl : 0<l) :
    (∫ x,hsSq (tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g) x) ∂round n)≤
      ∫ x,(ρ x*g x)^2 ∂round n := by
  let F := fun x=>ρ x*|g x|
  have hF : MemLp F 2 (round n) :=
    hG.norm.ae_eq ((round_support n).mono fun x hx=>by
      change ‖ρ x*g x‖=ρ x*|g x|
      rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le,Real.norm_eq_abs])
  let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let P := tensorRotationHeat hn l.toNNReal (normalChargeTensor ρ A g)
  have hP := normalCharge_rotation_heat_memLp hn hl pair hg (hG.integrable (by norm_num))
  let L := roundHeatL2At hn l (hF.toLp F)
  have hL := roundHeatAt_ae_heatApply hn hl hF
  have he : (∫ x,hsSq (P x) ∂round n)≤‖L‖^2 := by
    rw [hilbert_Lp_normSq]
    apply integral_mono_ae ((J.comp_memLp' hP).integrable_norm_pow (p:=2) (by norm_num))
      ((Lp.memLp L).integrable_norm_pow (p:=2) (by norm_num))
    filter_upwards [round_support n,hL] with x hx hLx
    have h := (normalCharge_rotation_heat_integrable hn hl pair hg (hG.integrable (by norm_num))).2.1 x hx
    change ‖J (P x)‖^2≤‖L x‖^2
    refine pow_le_pow_left₀ (norm_nonneg _) (h.trans ?_) _
    rw [show L x=heatApply (kernel n) l F x from hLx]
    exact le_abs_self _
  have hB := pow_le_pow_left₀ (norm_nonneg _) (roundHeatOperator_norm_apply_le (actual_heat_kernel hn) l (hF.toLp F)) 2
  refine he.trans (hB.trans_eq ?_)
  rw [hilbert_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [hF.coeFn_toLp] with x hx
  change ‖hF.toLp F x‖^2=(ρ x*g x)^2
  rw [hx,Real.norm_eq_abs,sq_abs]
  unfold F
  rw [mul_pow,mul_pow,sq_abs]

end YauGap.Recovery
