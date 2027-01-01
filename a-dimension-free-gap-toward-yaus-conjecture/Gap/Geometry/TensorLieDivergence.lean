module

public import Gap.Geometry.MixedAmbientDerivative

/-! # Infinitesimal naturality of the tensor divergence -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable local instance : NormedAlgebra ℚ (End n) := .restrictScalars ℚ ℝ (End n)

theorem coordinateRotation_end_derivative_zero (a b : Amb n) :
    HasDerivAt (fun t => (coordinateRotation a b t : End n)) (planeKilling a b) 0 := by
  let K := planeKilling a b
  change HasDerivAt (fun t : ℝ => exp (t • K)) K 0
  simpa only [zero_smul, exp_zero, one_mul, mul_one] using
    (hasDerivAt_exp_smul_const K (0 : ℝ))

/-- The actual derivative of pullback on one-forms in metric-dual form. -/
def vectorLieDerivative (K : End n) (Y : Amb n → Amb n) (x : Amb n) : Amb n :=
  fderiv ℝ Y x (K x) - K (Y x)

theorem vectorLieDerivative_contDiff (K : End n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (vectorLieDerivative K Y) :=
  ((hY.fderiv_right (by simp)).clm_apply K.contDiff).sub (K.contDiff.comp hY)

theorem coordinateRotation_vector_derivative_zero (a b x : Amb n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    HasDerivAt (fun t => rotateVector (coordinateRotation a b t) Y x)
      (vectorLieDerivative (planeKilling a b) Y x) 0 := by
  let K := planeKilling a b
  let g := fun t => coordinateRotation a b t
  let e := fun t => (g t : End n)
  let A := (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).toContinuousLinearEquiv.toContinuousLinearMap
  have hE : HasDerivAt e K 0 := coordinateRotation_end_derivative_zero a b
  have hE0 : e 0 = 1 := congrArg (fun g : TensorRotationGroup n => (g : End n))
    (coordinateRotation_zero a b)
  have hA : A K = -K := Rotation.star_planarGenerator a b
  have hS := A.hasFDerivAt.comp_hasDerivAt 0 hE
  rw [hA] at hS
  have hM := coordinateRotation_curve_derivative_zero a b x
  have hM0 : e 0 x = x := by rw [hE0]; rfl
  have hYd := ((hY.differentiable (by simp) (e 0 x)).hasFDerivAt).comp_hasDerivAt 0 hM
  have hD := hS.clm_apply hYd
  change HasDerivAt (fun t => rotateVector (g t) Y x)
    ((-K) (Y (e 0 x)) + A (e 0) (fderiv ℝ Y (e 0 x) (K x))) 0 at hD
  rw [hM0,hE0,show A (1 : End n) = 1 from star_one (End n)] at hD
  change HasDerivAt _ (-(K (Y x)) + fderiv ℝ Y x (K x)) 0 at hD
  simpa only [vectorLieDerivative, sub_eq_add_neg, add_comm] using hD

theorem coordinateRotation_spatial_derivative_zero {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (a b : Amb n)
    {W : Amb n × End n → F} (hW : ContDiff ℝ ∞ W) {D : Amb n → F}
    (hD : ∀ y, HasDerivAt (fun t => W (y,(coordinateRotation a b t : End n))) (D y) 0)
    (x : Amb n) :
    HasDerivAt (fun t => fderiv ℝ (fun y => W (y,(coordinateRotation a b t : End n))) x)
      (fderiv ℝ D x) 0 := by
  let K := planeKilling a b
  let e := fun t => (coordinateRotation a b t : End n)
  let Z := fun T : End n => fderiv ℝ (fun y => W (y,T)) x
  have hZ : ContDiff ℝ ∞ Z := contDiff_fderiv_prod_left hW x
  have hE : HasDerivAt e K 0 := coordinateRotation_end_derivative_zero a b
  have hE0 : e 0 = 1 := congrArg (fun g : TensorRotationGroup n => (g : End n))
    (coordinateRotation_zero a b)
  have hFirst (y : Amb n) : fderiv ℝ (fun T => W (y,T)) 1 K = D y := by
    have hd : ContDiff ℝ ∞ (fun T => W (y,T)) := hW.comp (contDiff_const.prodMk contDiff_id)
    have h := ((hd.differentiable (by simp) (e 0)).hasFDerivAt).comp_hasDerivAt 0 hE
    rw [hE0] at h
    exact h.unique (hD y)
  have hSecond := ((hZ.differentiable (by simp) (e 0)).hasFDerivAt).comp_hasDerivAt 0 hE
  have hMixed : fderiv ℝ Z (e 0) K = fderiv ℝ D x := by
    rw [hE0]
    change fderiv ℝ (fun T => fderiv ℝ (fun y => W (y,T)) x) 1 K = _
    rw [fderiv_fderiv_prod_comm_clm hW x 1 K,funext hFirst]
  rwa [hMixed] at hSecond

/-- The divergence commutes with the Lie derivative along each true
coordinate-plane Killing field. -/
theorem divTensor_lieDerivative (a b : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    divTensor (tensorLieDerivative (planeKilling a b) V) x =
      vectorLieDerivative (planeKilling a b) (divTensor V) x := by
  let K := planeKilling a b
  let g := fun t => coordinateRotation a b t
  let W := fun p : Amb n × End n => p.2.adjoint * V (p.2 p.1) * p.2
  have hW : ContDiff ℝ ∞ W := rotationTensor_contDiff_param hV
  have hFirst (y : Amb n) : HasDerivAt (fun t => W (y,(g t : End n)))
      (tensorLieDerivative K V y) 0 := coordinateRotation_tensor_derivative_zero a b y hV
  have hSecond := coordinateRotation_spatial_derivative_zero a b hW hFirst x
  have hDiv := (divTensorPost x).hasFDerivAt.comp_hasDerivAt 0 hSecond
  have hFun : (fun t => (divTensorPost x) (fderiv ℝ (rotateTensor (g t) V) x)) =
      fun t => rotateVector (g t) (divTensor V) x :=
    funext fun t => (divTensor_eq_post (rotateTensor (g t) V) x).symm.trans
      (divTensor_rotate (g t) hV x)
  change HasDerivAt (fun t => (divTensorPost x) (fderiv ℝ (rotateTensor (g t) V) x))
    (divTensorPost x (fderiv ℝ (tensorLieDerivative K V) x)) 0 at hDiv
  rw [hFun, ← divTensor_eq_post] at hDiv
  exact hDiv.unique (coordinateRotation_vector_derivative_zero a b x (contDiff_divTensor hV))

/-- The covariant derivative intertwines the infinitesimal vector and
two-tensor rotation actions. -/
theorem covD_vectorLieDerivative (a b : Amb n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x : Amb n) :
    covD (vectorLieDerivative (planeKilling a b) Y) x =
      tensorLieDerivative (planeKilling a b) (covD Y) x := by
  let K := planeKilling a b
  let g := fun t => coordinateRotation a b t
  let W := fun p : Amb n × End n => p.2.adjoint (Y (p.2 p.1))
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] End n := (C (proj x)).comp (C.flip (proj x))
  have hW : ContDiff ℝ ∞ W := rotationVector_contDiff_param hY
  have hFirst (y : Amb n) : HasDerivAt (fun t => W (y,(g t : End n)))
      (vectorLieDerivative K Y y) 0 := coordinateRotation_vector_derivative_zero a b y hY
  have hSecond := coordinateRotation_spatial_derivative_zero a b hW hFirst x
  have hCov := L.hasFDerivAt.comp_hasDerivAt 0 hSecond
  change HasDerivAt (fun t => L (fderiv ℝ (rotateVector (g t) Y) x))
    (covD (vectorLieDerivative K Y) x) 0 at hCov
  have hFun : (fun t => L (fderiv ℝ (rotateVector (g t) Y) x)) =
      fun t => rotateTensor (g t) (covD Y) x :=
    funext fun t => covD_rotateVector (g t) hY x
  rw [hFun] at hCov
  exact hCov.unique (coordinateRotation_tensor_derivative_zero a b x (contDiff_covD hY))

/-- Infinitesimal covariance can be applied twice because both derivatives
are smooth on the ambient space. -/
theorem divTensor_lieDerivative_second (a b : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    divTensor (tensorLieDerivative (planeKilling a b) (tensorLieDerivative (planeKilling a b) V)) x =
      vectorLieDerivative (planeKilling a b) (vectorLieDerivative (planeKilling a b) (divTensor V)) x := by
  rw [divTensor_lieDerivative a b (tensorLieDerivative_contDiff _ hV),
    funext (divTensor_lieDerivative a b hV)]

end YauGap.Geometry
