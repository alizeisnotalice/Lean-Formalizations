module

public import Gap.Geometry.TensorGradientRotation
public import Gap.Geometry.TensorLieDivergence
public import Gap.Geometry.PointwiseRoundBochner
public import Gap.Geometry.RoundBochnerScale

/-! # Trace estimates for the true spherical tensor gradient -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem tensorGradientSq_contDiff {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (tensorGradientSq V) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let J : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
  unfold tensorGradientSq
  dsimp only
  apply ContDiff.sum
  intro i _
  exact (J.contDiff.comp (covDTensor_contDiff hV (contDiff_const (c := e i)))).norm_sq ℝ

theorem hsSq_proj_eq (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    hsSq (proj x) = (n : ℝ)+1 := by
  rw [tensor_norm_sq_eq_trace _ (proj_inner_swap x)]
  have he : (proj x).comp (proj x) = proj x := ContinuousLinearMap.ext (proj_idempotent hn hx)
  rw [he,trace_proj hn hx]

theorem covDTensor_trace_eq_grad (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u : Amb n) :
    LinearMap.trace ℝ (Amb n) (covDTensor V x u).toLinearMap = ⟪gradS (roundTensorTrace V) x,u⟫_ℝ := by
  let p := roundTensorTrace V
  let w := proj x u
  let a := (n : ℝ)⁻¹ • x
  let K := planeKilling a w
  let g := fun t => coordinateRotation a w t
  let L : End n →L[ℝ] ℝ :=
    ((LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have hK : K = (n : ℝ)⁻¹ • planeKilling x w := planeKilling_smul_first _ _ _
  have hKx : K x = w := hK ▸ (planeKilling_horizontal hn hx (proj_tangent hn hx u)).1
  have hKhor (v : Amb n) : proj x (K (proj x v)) = 0 := by
    rw [hK]
    exact DFunLike.congr_fun (planeKilling_horizontal hn hx (proj_tangent hn hx u)).2 v
  have hU := coordinateRotation_tensor_derivative_zero a w x hV
  have hTrace := L.hasFDerivAt.comp_hasDerivAt 0 hU
  have hFun : (fun t => L (rotateTensor (g t) V x)) = fun t => p ((g t : End n) x) :=
    funext fun t => rotateTensor_trace (g t) V x
  change HasDerivAt (fun t => L (rotateTensor (g t) V x)) (L (tensorLieDerivative K V x)) 0 at hTrace
  rw [hFun,tensorLieDerivative_of_horizontal_planar a w hV hTan hx hKhor,
    show planeKilling a w x = w from hKx] at hTrace
  have hProjDir : covDTensor V x w = covDTensor V x u := by
    unfold covDTensor
    rw [proj_idempotent hn hx u]
  rw [hProjDir] at hTrace
  have hG0 : (g 0 : End n) x = x := by
    change (coordinateRotation a w 0 : End n) x = x
    rw [coordinateRotation_zero]
    rfl
  have hMove := coordinateRotation_curve_derivative_zero a w x
  have hP := (((contDiff_roundTensorTrace hV).differentiable (by simp) ((g 0 : End n) x)).hasFDerivAt
    ).comp_hasDerivAt 0 hMove
  rw [hG0,show planeKilling a w x = w from hKx] at hP
  have h := hTrace.unique hP
  change LinearMap.trace ℝ (Amb n) (covDTensor V x u).toLinearMap = _
  rw [show LinearMap.trace ℝ (Amb n) (covDTensor V x u).toLinearMap = L (covDTensor V x u) from rfl,h]
  rw [((contDiff_roundTensorTrace hV).differentiable (by simp) x).hasGradientAt.hasFDerivAt.fderiv]
  change ⟪gradient p x,proj x u⟫_ℝ = ⟪proj x (gradient p x),u⟫_ℝ
  exact (proj_inner_swap x _ _).symm

theorem grad_trace_sq_le_tensorGradientSq (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ‖gradS (roundTensorTrace V) x‖^2 ≤ ((n : ℝ)+1) * tensorGradientSq V x := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let p := roundTensorTrace V
  let m : ℝ := (n : ℝ)+1
  have hTr (u : Amb n) : ⟪gradS p x,u⟫_ℝ^2 ≤ m * hsSq (covDTensor V x u) := by
    let A := covDTensor V x u
    have hP : (proj x).comp A = A := by
      ext1 v
      change proj x (proj x (fderiv ℝ V x (proj x u) (proj x v))) =
        proj x (fderiv ℝ V x (proj x u) (proj x v))
      exact proj_idempotent hn hx _
    have hz : ⟪gradS p x,u⟫_ℝ = ⟪tensorCoordinates A,tensorCoordinates (proj x)⟫_ℝ := by
      rw [tensor_inner_eq_trace _ _ (proj_inner_swap x),hP,covDTensor_trace_eq_grad hn hV hTan hx]
    rw [hz]
    have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (tensorCoordinates A)
      (tensorCoordinates (proj x))) 2
    rw [sq_abs, mul_pow, ← hsSq, ← hsSq, hsSq_proj_eq hn hx,mul_comm] at hh
    exact hh
  have hE : ‖gradS p x‖^2 = ∑ i, ⟪gradS p x,e i⟫_ℝ^2 := by
    symm
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left (gradS p x)
  change ‖gradS p x‖^2 ≤ m * ∑ i, hsSq (covDTensor V x (e i))
  rw [hE,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hTr (e i)

theorem tensorGradientSq_scalar_metric (hn : 0 < n) {f : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    tensorGradientSq (fun y => f y • proj y) x = ((n : ℝ)+1) * ‖gradS f x‖^2 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have he (u : Amb n) : fderiv ℝ f x (proj x u) = ⟪gradS f x,u⟫_ℝ := by
    rw [(hf.differentiable (by simp) x).hasGradientAt.hasFDerivAt.fderiv]
    exact (proj_inner_swap x _ _).symm
  have hE : ‖gradS f x‖^2 = ∑ i, ⟪gradS f x,e i⟫_ℝ^2 := by
    symm
    simpa only [Real.norm_eq_abs,sq_abs] using e.sum_sq_norm_inner_left (gradS f x)
  change ∑ i, hsSq (covDTensor (fun y => f y • proj y) x (e i)) = _
  simp_rw [covDTensor_scalar_metric hn hf hx,he,hsSq_smul,hsSq_proj_eq hn hx]
  rw [hE,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end YauGap.Geometry
