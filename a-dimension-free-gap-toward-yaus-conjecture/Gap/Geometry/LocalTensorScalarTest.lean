module

public import Gap.Geometry.LocalScalarPrimitiveMeasurable
public import Gap.Geometry.HeatTraceCommutation
public import Gap.Angular.LocalHessianPrimitive
public import Gap.Geometry.WeakLocalTensorSum

/-! # Moving the scalar primitive and the tensor heat onto one fixed volume test -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Recovery YauGap.Heat
open scoped Topology ContDiff InnerProductSpace Interval ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

theorem scalar_rotation_primitive_pair (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, scalarRotationPrimitive hn t f x*g x ∂round n) =
      ∫ x, f x*scalarRotationPrimitive hn t g x ∂round n := by
  let μ := volume.restrict (Ioc 0 t)
  let F (z : Amb n × ℝ) := scalarRotationHeat hn z.2.toNNReal f z.1*g z.1
  let G (z : Amb n × ℝ) := f z.1*scalarRotationHeat hn z.2.toNNReal g z.1
  have hF : Continuous F := ((scalarRotationHeat_joint_continuous hn hf.continuous).comp continuous_swap).mul
    (hg.continuous.comp continuous_fst)
  have hG : Continuous G := (hf.continuous.comp continuous_fst).mul
    ((scalarRotationHeat_joint_continuous hn hg.continuous).comp continuous_swap)
  have hFi := local_jointIntegrable_round_time (t := t) F hF
  have hGi := local_jointIntegrable_round_time (t := t) G hG
  have hLeft (x : Amb n) : scalarRotationPrimitive hn t f x*g x = ∫ a, F (x,a) ∂μ := by
    unfold scalarRotationPrimitive
    rw [intervalIntegral.integral_of_le ht]
    change _ = ∫ a, scalarRotationHeat hn a.toNNReal f x*g x ∂μ
    exact (integral_mul_const _ _).symm
  have hRight (x : Amb n) : f x*scalarRotationPrimitive hn t g x = ∫ a, G (x,a) ∂μ := by
    unfold scalarRotationPrimitive
    rw [intervalIntegral.integral_of_le ht]
    change _ = ∫ a, f x*scalarRotationHeat hn a.toNNReal g x ∂μ
    exact (integral_const_mul _ _).symm
  simp_rw [hLeft,hRight]
  have hFL : (∫ x, ∫ a,F (x,a) ∂μ ∂round n) = ∫ a,∫ x,F (x,a) ∂round n ∂μ :=
    integral_integral_swap hFi
  have hGL : (∫ x, ∫ a,G (x,a) ∂μ ∂round n) = ∫ a,∫ x,G (x,a) ∂round n ∂μ :=
    integral_integral_swap hGi
  rw [hFL,hGL]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  have h1 : (∫ x,F (x,a) ∂round n) = ∫ x,heatApply (kernel n) a f x*g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change scalarRotationHeat hn a.toNNReal f x*g x = _
    rw [scalarRotationHeat_eq_heatApply hn ha.1 hf.continuous hx]
  have h2 : (∫ x,G (x,a) ∂round n) = ∫ x,f x*heatApply (kernel n) a g x ∂round n := by
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change f x*scalarRotationHeat hn a.toNNReal g x = _
    rw [scalarRotationHeat_eq_heatApply hn ha.1 hg.continuous hx]
  rw [h1,h2]
  exact round_heat_pair_symm (actual_heat_kernel hn) hf hg ha.1

def localTensorScalarTest (hn : 0 < n) (t : ℝ) (A : Amb n → End n)
    (W : SmoothSymTangentTensorFields n) (x : Amb n) : ℝ :=
  scalarRotationPrimitive hn t (divS (divTensor W.val)) x +
  ⟪tensorCoordinates (complement A x),tensorCoordinates (W.val x-tensorRotationHeat hn t.toNNReal W.val x)⟫_ℝ

theorem localTensorScalarTest_smooth (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) {t : ℝ} (ht : 0 ≤ t) (W : SmoothSymTangentTensorFields n) :
    ContDiff ℝ ∞ (localTensorScalarTest hn t A W) := by
  have hW := (smoothSymTangent W).1
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  refine (scalar_rotation_primitive_smooth hn ht (contDiff_divS (contDiff_divTensor hW))).add ?_
  exact (J.contDiff.comp (contDiff_proj.sub pair.2.1)).inner ℝ
    (J.contDiff.comp (hW.sub (tensorRotationHeat_contDiff hn t.toNNReal hW)))

set_option maxHeartbeats 1250000 in
theorem smooth_local_tensor_scalar_test (hn : 0 < n) {ρ g : Amb n → ℝ} {A : Amb n → End n}
    (pair : SmoothPair ρ A) (hg : ContDiff ℝ ∞ g) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (W : SmoothSymTangentTensorFields n) :
    roundTensorPair n (localHeatCorrectedTensor hn pair hg hs ht) W.val =
      ∫ x, (ρ x*g x)*localTensorScalarTest hn t A W x ∂round n := by
  let f := ρ*g
  let P := normalChargeTensor ρ A g
  let U := Transfer.primitiveAt hn (pair.1.mul hg) hs ht
  let V := divS (divTensor W.val)
  let Q := tensorRotationHeat hn t.toNNReal
  obtain ⟨hW,hTan,hSym⟩ := smoothSymTangent W
  have hf : ContDiff ℝ ∞ f := pair.1.mul hg
  have hV : ContDiff ℝ ∞ V := contDiff_divS (contDiff_divTensor hW)
  have hP : ContDiff ℝ ∞ P := normalChargeTensor_smooth pair hg
  have hU : ContDiff ℝ ∞ U := Transfer.smooth_primitiveAt hn hf hs ht
  have hQW : ContDiff ℝ ∞ (Q W.val) := tensorRotationHeat_contDiff hn t.toNNReal hW
  have hQP : ContDiff ℝ ∞ (Q P) := tensorRotationHeat_contDiff hn t.toNNReal hP
  have hUH : ContDiff ℝ ∞ (hessS U) := contDiff_covD (contDiff_gradS hU)
  have hPrim : s*roundTensorPair n (hessS U) W.val =
      ∫ x, f x*scalarRotationPrimitive hn t V x ∂round n := by
    rw [round_hess_tensor_green_twice hn hU hW hTan hSym,← integral_const_mul,
      ← scalar_rotation_primitive_pair hn hf hV ht.le]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change s*(U x * V x) = _
    rw [show U x = s⁻¹*Endpoint.roundHeatPrimitive n t f x from Transfer.primitiveAt_value hn hf hs ht hx,
      ← scalar_rotation_primitive_eq hn hf.continuous ht.le hx]
    field_simp
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  let a (x : Amb n) := f x*scalarRotationPrimitive hn t V x
  let b (x : Amb n) := f x*⟪J (complement A x),J (W.val x)⟫_ℝ
  let c (x : Amb n) := f x*⟪J (complement A x),J (Q W.val x)⟫_ℝ
  have hA : Integrable a (round n) := round_integrable_of_continuous
    (hf.continuous.mul (scalar_rotation_primitive_smooth hn ht.le hV).continuous)
  have hB : Integrable b (round n) := round_integrable_of_continuous (hf.continuous.mul
    ((J.continuous.comp (continuous_complement pair.2.1.continuous)).inner (J.continuous.comp hW.continuous)))
  have hC : Integrable c (round n) := round_integrable_of_continuous (hf.continuous.mul
    ((J.continuous.comp (continuous_complement pair.2.1.continuous)).inner (J.continuous.comp hQW.continuous)))
  have hD (Z : Amb n → End n) :
      roundTensorPair n P Z = ∫ x, f x*⟪J (complement A x),J (Z x)⟫_ℝ ∂round n := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪J ((f x) • complement A x),J (Z x)⟫_ℝ = f x*⟪J (complement A x),J (Z x)⟫_ℝ
      rw [map_smul,real_inner_smul_left]
  change roundTensorPair n (s • hessS U + P-Q P) W.val = _
  rw [roundTensorPair_sub_left hn (hUH.continuous.const_smul s |>.add hP.continuous)
    hQP.continuous hW.continuous,roundTensorPair_add_left hn (hUH.continuous.const_smul s) hP.continuous hW.continuous,
    roundTensorPair_smul_left,hPrim,← roundTensorPair_heat_selfAdjoint_all hn _ hP.continuous hW.continuous,hD,hD]
  change (∫ x,a x ∂round n)+(∫ x,b x ∂round n)-(∫ x,c x ∂round n) = _
  have hAB : Integrable (fun x => a x+b x) (round n) := hA.add hB
  rw [← integral_add hA hB,← integral_sub hAB hC]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change a x+b x-c x =
      f x*(scalarRotationPrimitive hn t V x+⟪J (complement A x),J (W.val x-Q W.val x)⟫_ℝ)
    rw [map_sub,inner_sub_right]
    unfold a b c
    ring

end YauGap.Geometry
