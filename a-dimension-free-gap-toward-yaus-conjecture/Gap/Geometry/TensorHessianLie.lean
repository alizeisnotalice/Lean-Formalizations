module

public import Gap.Geometry.TensorGradientRotation
public import Gap.Geometry.TensorLieDivergence

/-! # Lie differentiation of the genuine spherical covariant tensor gradient -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

/-- The covariant gradient with its tangent direction slot bundled linearly. -/
def covDTensorLinear (V : Amb n → End n) (x : Amb n) : Amb n →L[ℝ] End n :=
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  ((C (proj x)).comp (C.flip (proj x))).comp ((fderiv ℝ V x).comp (proj x))

theorem covDTensorLinear_apply (V : Amb n → End n) (x u : Amb n) :
    covDTensorLinear V x u = covDTensor V x u := rfl

theorem covDTensor_fixed_tangent (hn : 0 < n) (V : Amb n → End n) (u : Amb n) :
    TangentRoundTensor (fun y => covDTensor V y u) := by
  intro y hy
  refine ⟨?_,fun v => proj_tangent hn hy _⟩
  change proj y (fderiv ℝ V y (proj y u) (proj y y)) = 0
  rw [proj_position_zero hn hy,map_zero,map_zero]

/-- For a Killing rotation with zero covariant derivative at the point,
its Lie derivative on the covariant gradient is exactly the ordered
second covariant derivative in the horizontal direction. -/
theorem covDTensor_lieDerivative_of_horizontal (hn : 0 < n)
    (a b : Amb n) {V : Amb n → End n} (hV : ContDiff ℝ ∞ V)
    {x u : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hHor : ∀ w, proj x (planeKilling a b (proj x w)) = 0)
    (hU : proj x u = u) :
    covDTensor (tensorLieDerivative (planeKilling a b) V) x u =
      covDTensor (fun y => covDTensor V y u) x (planeKilling a b x) := by
  let K := planeKilling a b
  let g := fun t => coordinateRotation a b t
  let e := fun t => (g t : End n)
  let W := fun p : Amb n × End n => p.2.adjoint * V (p.2 p.1) * p.2
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L₀ := ContinuousLinearMap.apply ℝ (End n) (proj x u)
  let L : (Amb n →L[ℝ] End n) →L[ℝ] End n :=
    ((C (proj x)).comp (C.flip (proj x))).comp L₀
  have hW : ContDiff ℝ ∞ W := rotationTensor_contDiff_param hV
  have hFirst (y : Amb n) : HasDerivAt (fun t => W (y,(g t : End n)))
      (tensorLieDerivative K V y) 0 := coordinateRotation_tensor_derivative_zero a b y hV
  have hSecond := coordinateRotation_spatial_derivative_zero a b hW hFirst x
  have hLeft := L.hasFDerivAt.comp_hasDerivAt 0 hSecond
  change HasDerivAt (fun t => covDTensor (rotateTensor (g t) V) x u)
    (covDTensor (tensorLieDerivative K V) x u) 0 at hLeft
  have hEq : (fun t => covDTensor (rotateTensor (g t) V) x u) =
      fun t => rotateTensor (g t) (fun y => covDTensor V y (e t u)) x :=
    funext fun t => covDTensor_rotateTensor (g t) hV x u
  rw [hEq] at hLeft
  let T : Amb n × Amb n → End n := fun p => covDTensor V p.1 p.2
  have hT : ContDiff ℝ ∞ T := covDTensor_contDiff_joint hV
  have hE : HasDerivAt e K 0 := coordinateRotation_end_derivative_zero a b
  have hE0 : e 0 = 1 := congrArg (fun g : TensorRotationGroup n => (g : End n))
    (coordinateRotation_zero a b)
  have hEx : e 0 x = x := by rw [hE0]; rfl
  have hEu : e 0 u = u := by rw [hE0]; rfl
  have hX : HasDerivAt (fun t => e t x) (K x) 0 := coordinateRotation_curve_derivative_zero a b x
  have hY : HasDerivAt (fun t => e t u) (K u) 0 := coordinateRotation_curve_derivative_zero a b u
  have hY0 : HasDerivAt (fun _ : ℝ => u) 0 0 := hasDerivAt_const 0 u
  have hV1 : HasDerivAt (fun t => (e t x,e t u)) (K x,K u) 0 := hX.prodMk hY
  have hF1 : HasDerivAt (fun t => (e t x,u)) (K x,0) 0 := hX.prodMk hY0
  have hVary := ((hT.differentiable (by simp) (e 0 x,e 0 u)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hV1
  have hFixed := ((hT.differentiable (by simp) (e 0 x,u)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hF1
  rw [hEx,hEu] at hVary
  rw [hEx] at hFixed
  let P := fderiv ℝ T (x,u) (K x,0)
  have hZero : fderiv ℝ T (x,u) (0,K u) = 0 := by
    rw [← fderiv_prod_right_apply hT x u (K u)]
    have he : (fun z => T (x,z)) = covDTensorLinear V x := rfl
    rw [he, (covDTensorLinear V x).hasFDerivAt.fderiv]
    change covDTensor V x (K u) = 0
    have hh : proj x (K u) = 0 := hU ▸ hHor u
    unfold covDTensor
    rw [hh,map_zero,ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero]
  have hEqD : fderiv ℝ T (x,u) (K x,K u) = P := by
    rw [show (K x,K u) = (K x,0)+(0,K u) by simp,map_add,hZero,add_zero]
  rw [hEqD] at hVary
  have hS : HasDerivAt (fun t => (star (g t) : End n)) (-K) 0 := by
    let S := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
    have h := S.hasFDerivAt.comp_hasDerivAt 0 hE
    have hK : S K = -K := Rotation.star_planarGenerator a b
    rw [hK] at h
    exact h
  have hRightVary := (hS.mul hVary).mul hE
  have hRightFixed := (hS.mul hFixed).mul hE
  change HasDerivAt (fun t => rotateTensor (g t) (fun y => covDTensor V y (e t u)) x)
    (((-K * T (e 0 x,e 0 u) + (star (g 0) : End n) * P) * e 0 +
      ((star (g 0) : End n) * T (e 0 x,e 0 u)) * K)) 0 at hRightVary
  change HasDerivAt (fun t => rotateTensor (g t) (fun y => covDTensor V y u) x)
    (((-K * T (e 0 x,u) + (star (g 0) : End n) * P) * e 0 +
      ((star (g 0) : End n) * T (e 0 x,u)) * K)) 0 at hRightFixed
  rw [hEx,hEu] at hRightVary
  rw [hEx] at hRightFixed
  have hD := hRightFixed.unique
    (coordinateRotation_tensor_derivative_zero a b x (covDTensor_contDiff hV (contDiff_const (c := u))))
  have hL := hLeft.unique hRightVary
  rw [hL,hD]
  exact tensorLieDerivative_of_horizontal_planar a b
    (covDTensor_contDiff hV (contDiff_const (c := u))) (covDTensor_fixed_tangent hn V u) hx hHor

end YauGap.Geometry
