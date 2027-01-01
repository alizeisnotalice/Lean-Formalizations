module

public import Gap.Recovery.ActualRecoveryWeakHessianPair
public import Gap.Recovery.IntegrableRecoveryTensor

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

set_option maxHeartbeats 1000000 in
/-- Exact scalar test of the actual weak detector remainder, as defined
in the original M:27. The time-integrated Poisson Hessian and Borel
normal tensor heat are genuine original fields. -/
theorem recovery_closed_remainder_scalar_test (hn : 0<n)
    (pair : SmoothPair ρ A) {g : Amb n→ℝ} (hg : Measurable g)
    (hF : MemLp (fun x=>ρ x*g x) 2 (round n))
    {l B : ℝ} (hl : 0<l) (hB : ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤B)
    (W : SmoothSymTangentTensorFields n) :
    let U := closedRecoveryPrimitive hn hl.le hF
    let P := normalChargeTensor ρ A g
    let Q := tensorRotationHeat hn l.toNNReal P
    let Z x := roundH2Hess U x+P x-Q x
    roundTensorPair n Z W.val=∫ x,(ρ x*g x)*localTensorScalarTest hn l A W x ∂round n := by
  intro U P Q Z
  let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  have hW := (smoothSymTangent W).1.continuous
  have hP : MemLp P 2 (round n) := normalChargeTensor_memLp_of_source hn pair hg hF
  have hQ : MemLp Q 2 (round n) := normalCharge_rotation_heat_memLp hn hl pair hg (hF.integrable (by norm_num))
  have hU : MemLp (roundH2Hess U) 2 (round n) := Lp.memLp _
  have hIW : MemLp (fun x=>J (W.val x)) 2 (round n) := smoothSymTangent_memLp W
  have hi (V : Amb n→End n) (hV : MemLp V 2 (round n)) :
      Integrable (fun x=>⟪J (V x),J (W.val x)⟫_ℝ) (round n) := by
    let hV' := J.comp_memLp' hV
    apply (L2.integrable_inner (hV'.toLp _) (hIW.toLp _)).congr
    filter_upwards [hV'.coeFn_toLp,hIW.coeFn_toLp] with x hx hy
    rw [hx,hy]
    rfl
  have hEq : roundTensorPair n Z W.val=roundTensorPair n (roundH2Hess U) W.val+
      roundTensorPair n P W.val-roundTensorPair n Q W.val := by
    change (∫ x,⟪J (Z x),J (W.val x)⟫_ℝ ∂round n)=
      (∫ x,⟪J (roundH2Hess U x),J (W.val x)⟫_ℝ ∂round n)+
      (∫ x,⟪J (P x),J (W.val x)⟫_ℝ ∂round n)-
      (∫ x,⟪J (Q x),J (W.val x)⟫_ℝ ∂round n)
    have hsub := integral_sub ((hi _ hU).add (hi _ hP)) (hi _ hQ)
    simp only [Pi.add_apply] at hsub
    rw [← integral_add (hi _ hU) (hi _ hP),← hsub]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change ⟪J (roundH2Hess U x+P x-Q x),J (W.val x)⟫_ℝ=_
    rw [map_sub,map_add,inner_sub_left,inner_add_left]
  have hPB (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖J (P x)‖≤B := by
    have hh : ‖J (P x)‖≤|ρ x*g x| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      change hsSq ((ρ x*g x) • complement A x)≤_
      rw [hsSq,map_smul,norm_smul,mul_pow,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (complement_hsSq_le_one hn hx (pair.2.2.2 x hx).2.1)
    exact hh.trans (hB x hx)
  obtain ⟨D,hD⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (J.continuous.comp hW).continuousOn
  have hWB (x : Amb n) (hx : ‖x‖=Real.sqrt n) : ‖J (W.val x)‖≤D :=
    hD x (mem_sphere_zero_iff_norm.mpr hx)
  have hPm : Measurable P :=
    (pair.1.continuous.measurable.mul hg).smul (continuous_complement pair.2.1.continuous).measurable
  have hHeat : roundTensorPair n Q W.val=roundTensorPair n P (tensorRotationHeat hn l.toNNReal W.val) :=
    (recovery_tensorPair_heat_selfAdjoint_bounded hn l.toNNReal hPm hW.measurable hPB hWB).symm
  have hPrim := recovery_weak_primitive_hessian_test hn hl hF W
  change roundTensorPair n (roundH2Hess U) W.val=_ at hPrim
  let a x := ρ x*g x*scalarRotationPrimitive hn l (divS (divTensor W.val)) x
  let b x := ρ x*g x*⟪J (complement A x),J (W.val x)⟫_ℝ
  let c x := ρ x*g x*⟪J (complement A x),J (tensorRotationHeat hn l.toNNReal W.val x)⟫_ℝ
  have hI (F : Amb n→ℝ) (hF' : Continuous F) : Integrable (fun x=>ρ x*g x*F x) (round n) :=
    memLp_one_iff_integrable.mp (hF.mul (memLp_roundSupport (round_support n) hF'))
  have ha : Integrable a (round n) := hI _ (scalar_rotation_primitive_smooth hn hl.le
    (contDiff_divS (contDiff_divTensor (smoothSymTangent W).1))).continuous
  have hb : Integrable b (round n) := hI _
    ((J.continuous.comp (continuous_complement pair.2.1.continuous)).inner (J.continuous.comp hW))
  have hc : Integrable c (round n) := hI _
    ((J.continuous.comp (continuous_complement pair.2.1.continuous)).inner
      (J.continuous.comp (tensorRotationHeat_contDiff hn _ (smoothSymTangent W).1).continuous))
  have he (V : Amb n→End n) : roundTensorPair n P V=
      ∫ x,(ρ x*g x)*⟪J (complement A x),J (V x)⟫_ℝ ∂round n := by
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change ⟪J ((ρ x*g x) • complement A x),J (V x)⟫_ℝ=_
    rw [map_smul,real_inner_smul_left]
  rw [hEq,hPrim,hHeat,he,he]
  change (∫ x,a x ∂round n)+(∫ x,b x ∂round n)-(∫ x,c x ∂round n)=_
  have hsub := integral_sub (ha.add hb) hc
  simp only [Pi.add_apply] at hsub
  rw [← integral_add ha hb,← hsub]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change a x+b x-c x=_
  unfold a b c localTensorScalarTest
  change _=(ρ x*g x)*(scalarRotationPrimitive hn l (divS (divTensor W.val)) x+
    ⟪J (complement A x),J (W.val x-tensorRotationHeat hn l.toNNReal W.val x)⟫_ℝ)
  rw [map_sub,inner_sub_right]
  ring

end YauGap.Recovery
