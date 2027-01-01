module

public import Gap.Recovery.ActualRecoveryBorelTensorAdjoint
public import Gap.Recovery.ClosedRecoveryCharge
public import Gap.Geometry.WeakLocalTensorHessianTest

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace Limit
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ}

/-- Genuine weak twofold Hessian integration by parts in the actual
closed round graph, with original tensor test. -/
theorem recovery_weak_hessian_green_twice (hn : 0<n) (u : RoundDomain n)
    (W : SmoothSymTangentTensorFields n) :
    roundTensorPair n (roundH2Hess u) W.val=
      ∫ x,roundH2Value u x*divS (divTensor W.val) x ∂round n := by
  let μ := round n
  let J : End n→L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let H := (J.compLpL 2 μ).comp (roundH2Hess (τ:=μ) (hτ:=round_support n))
  let V := roundH2Value (n:=n) (τ:=μ) (hτ:=round_support n)
  let hW := (smoothSymTangent W).1
  let z := divS (divTensor W.val)
  have hz : ContDiff ℝ ∞ z := contDiff_divS (contDiff_divTensor hW)
  let v := (memLp_roundSupport (round_support n) hz.continuous).toLp z
  let B := smoothSymTangentToLp W
  have hP (a : RoundDomain n) :
      ⟪H a,B⟫_ℝ=roundTensorPair n (roundH2Hess a) W.val := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [J.coeFn_compLpL (roundH2Hess a),smoothSymTangentToLp_ae W] with x hx hy
    change ⟪H a x,B x⟫_ℝ=_
    change H a x=J (roundH2Hess a x) at hx
    rw [hx,show B x=Geometry.tensorCoordinates (W.val x) from hy]
    rfl
  have hQ (a : RoundDomain n) : ⟪V a,v⟫_ℝ=∫ x,roundH2Value a x*z x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_roundSupport (round_support n) hz.continuous).coeFn_toLp] with x hx
    change ⟪V a x,v x⟫_ℝ=_
    rw [show v x=z x from hx,Real.inner_apply,mul_comm]
  have hC : IsClosed {a : RoundDomain n|⟪H a,B⟫_ℝ=⟪V a,v⟫_ℝ} :=
    isClosed_eq (H.continuous.inner continuous_const) (V.continuous.inner continuous_const)
  have hDense := smoothRoundH2_denseRange (round_support n)
  have hu : u∈{a : RoundDomain n|⟪H a,B⟫_ℝ=⟪V a,v⟫_ℝ} := by
    apply closure_minimal _ hC (hDense u)
    rintro a ⟨f,rfl⟩
    change ⟪H (smoothRoundH2 μ (round_support n) f.val f.property),B⟫_ℝ=
      ⟪V (smoothRoundH2 μ (round_support n) f.val f.property),v⟫_ℝ
    rw [hP,hQ]
    have he := roundH2Hess_smooth_ae (τ:=μ) (hτ:=round_support n) f.property
    have he' := (memLp_roundSupport (round_support n) (SmoothSphereTests.smooth f).continuous).coeFn_toLp
    have A : roundTensorPair n (roundH2Hess (smoothRoundH2 μ (round_support n) f.val f.property)) W.val=
        roundTensorPair n (hessS f.val) W.val := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      change ⟪J (roundH2Hess (smoothRoundH2 μ (round_support n) f.val f.property) x),J (W.val x)⟫_ℝ=
        ⟪J (hessS f.val x),J (W.val x)⟫_ℝ
      rw [hx]
    rw [A,round_hess_tensor_green_twice hn f.property hW (smoothSymTangent W).2.1 (smoothSymTangent W).2.2]
    apply integral_congr_ae
    filter_upwards [he'] with x hx
    change roundH2Value (smoothRoundH2 μ (round_support n) f.val f.property) x=f.val x at hx
    change f.val x*z x=roundH2Value (smoothRoundH2 μ (round_support n) f.val f.property) x*z x
    rw [hx]
  rw [← hP,← hQ]
  exact hu

/-- Actual scalar Hessian primitive paired at the original finite
heat time, with no smoothness of the Borel charge assumed. -/
theorem recovery_weak_primitive_hessian_test (hn : 0<n) {l : ℝ} (hl : 0<l)
    {f : Amb n→ℝ} (hf : MemLp f 2 (round n))
    (W : SmoothSymTangentTensorFields n) :
    roundTensorPair n (roundH2Hess (closedRecoveryPrimitive hn hl.le hf)) W.val=
      ∫ x,f x*scalarRotationPrimitive hn l (divS (divTensor W.val)) x ∂round n := by
  let z := divS (divTensor W.val)
  have hz := (contDiff_divS (contDiff_divTensor (smoothSymTangent W).1)).continuous
  let v := (memLp_roundSupport (round_support n) hz).toLp z
  let u := closedRecoveryPrimitive hn hl.le hf
  rw [recovery_weak_hessian_green_twice hn u W]
  have he : (∫ x,roundH2Value u x*z x ∂round n)=⟪roundH2Value u,v⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_roundSupport (round_support n) hz).coeFn_toLp] with x hx
    change roundH2Value u x*z x=⟪roundH2Value u x,v x⟫_ℝ
    rw [show v x=z x from hx,Real.inner_apply,mul_comm]
  rw [he,show roundH2Value u=roundHeatL2Primitive hn hl.le (hf.toLp f) from
    (roundPrimitiveGraphMap_spec hn hl.le _).1,roundHeatL2Primitive_symmetric hn hl.le,L2.inner_def]
  have hV := roundHeatL2Primitive_continuous_rep hn hl.le hz
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hV,round_support n] with x hx hy hS
  change ⟪hf.toLp f x,roundHeatL2Primitive hn hl.le v x⟫_ℝ=_
  rw [hx,hy,← scalar_rotation_primitive_eq hn hz hl.le hS,Real.inner_apply,mul_comm]

end YauGap.Recovery
