module

public import Gap.Angular.PhysicalCurlGraph

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Endpoint YauGap.Moving YauGap.Recovery YauGap.Selection

variable {n : ℕ}

theorem smoothTensorCurlToLp_add (U V : SmoothSymTangentTensorFields n) :
    smoothTensorCurlToLp (U+V) = smoothTensorCurlToLp U+smoothTensorCurlToLp V := by
  apply Lp.ext
  filter_upwards [smoothTensorCurlToLp_ae (U+V),smoothTensorCurlToLp_ae U,smoothTensorCurlToLp_ae V,
    Lp.coeFn_add (smoothTensorCurlToLp U) (smoothTensorCurlToLp V)] with x h hu hv hUV
  rw [h,hUV,Pi.add_apply,hu,hv]
  exact roundCurlRankThree_add_fields (smoothSymTangent U).1 (smoothSymTangent V).1 x

theorem smoothTensorCurlToLp_smul (a : ℝ) (U : SmoothSymTangentTensorFields n) :
    smoothTensorCurlToLp (a • U) = a • smoothTensorCurlToLp U := by
  apply Lp.ext
  filter_upwards [smoothTensorCurlToLp_ae (a • U),smoothTensorCurlToLp_ae U,
    Lp.coeFn_smul a (smoothTensorCurlToLp U)] with x h hu hsv
  rw [h,hsv,Pi.smul_apply,hu]
  exact roundCurlRankThree_smul_field a U.val x

def roundScalarTensorLp (T : SmoothSymTangentTensorFields n) :
    Lp ℝ 2 (round n) →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  let A x := ContinuousLinearMap.toSpanSingleton ℝ (tensorCoordinates (T.val x))
  let hA := (ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
    (tensorCoordinates.toContinuousLinearMap.continuous.comp (smoothSymTangent T).1.continuous)
  roundContinuousFiber A hA

theorem roundScalarTensorLp_ae (T : SmoothSymTangentTensorFields n) (f : Lp ℝ 2 (round n)) :
    roundScalarTensorLp T f =ᵐ[round n] fun x ↦ f x • tensorCoordinates (T.val x) :=
  roundContinuousFiber_ae (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (tensorCoordinates (T.val x)))
    ((ContinuousLinearMap.toSpanSingletonLIE (𝕜 := ℝ) (E := TensorCoordinates n)).continuous.comp
      (tensorCoordinates.toContinuousLinearMap.continuous.comp (smoothSymTangent T).1.continuous)) f

def roundHessTensorLp : RoundDomain n →L[ℝ] Lp (TensorCoordinates n) 2 (round n) :=
  (roundContinuousFiber (fun _ : Amb n ↦ tensorCoordinatesCLM n) continuous_const).comp roundH2Hess

theorem roundHessTensorLp_ae (y : RoundDomain n) :
    roundHessTensorLp y =ᵐ[round n] fun x ↦ tensorCoordinates (roundH2Hess y x) :=
  roundContinuousFiber_ae (fun _ : Amb n ↦ tensorCoordinatesCLM n) continuous_const (roundH2Hess y)

end YauGap.Geometry
