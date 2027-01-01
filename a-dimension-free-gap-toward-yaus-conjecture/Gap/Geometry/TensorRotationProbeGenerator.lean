module

public import Gap.Geometry.TensorRoughLaplacian
public import Gap.Angular.RotationPolynomialEvolution

/-! # Scalar tensor probes of the true rotation heat generator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.L2Operator

namespace YauGap.Geometry

variable {n : ℕ}

theorem coordinateRotation_tensor_derivative (a b x : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (s : ℝ) :
    HasDerivAt (fun t => rotateTensor (coordinateRotation a b t) V x)
      (rotateTensor (coordinateRotation a b s) (tensorLieDerivative (planeKilling a b) V) x) s := by
  let g := coordinateRotation a b s
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] End n := (C (star g : End n)).comp (C.flip (g : End n))
  let y := (g : End n) x
  have hD := L.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_tensor_derivative_zero a b y hV)
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hd := hD.scomp_of_eq s hInner (show (0 : ℝ) = s-s from (sub_self s).symm)
  have hE : (fun t => rotateTensor (coordinateRotation a b t) V x) =
      fun t => L (rotateTensor (coordinateRotation a b (t-s)) V y) := by
    funext t
    change rotateTensor (coordinateRotation a b t) V x =
      rotateTensor g (rotateTensor (coordinateRotation a b (t-s)) V) x
    rw [rotateTensor_comp, ← coordinateRotation_add, sub_add_cancel]
  rw [hE]
  change HasDerivAt (fun t => L (rotateTensor (coordinateRotation a b (t-s)) V y))
    ((1-0 : ℝ) • L (tensorLieDerivative (planeKilling a b) V y)) s at hd
  have hVal : L (tensorLieDerivative (planeKilling a b) V y) =
      rotateTensor g (tensorLieDerivative (planeKilling a b) V) x := by
    ext1 w
    rfl
  rw [hVal] at hd
  simpa only [sub_zero,one_smul] using hd

theorem coordinateRotation_tensorProbe_deriv2 (a b x u v : Amb n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    deriv (deriv (fun t => ⟪u, rotateTensor (coordinateRotation a b t) V x v⟫_ℝ)) 0 =
      ⟪u,tensorLieDerivative (planeKilling a b) (tensorLieDerivative (planeKilling a b) V) x v⟫_ℝ := by
  let K := planeKilling a b
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  have hEq : deriv (fun t => ⟪u, rotateTensor (coordinateRotation a b t) V x v⟫_ℝ) =
      fun t => L (rotateTensor (coordinateRotation a b t) (tensorLieDerivative K V) x) := by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_tensor_derivative a b x hV t)).deriv
  rw [hEq]
  have hD := coordinateRotation_tensor_derivative_zero a b x (tensorLieDerivative_contDiff K hV)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hD).deriv

/-- The differential generator tested by a coefficient of the rotation of
a genuine smooth symmetric tangent tensor. -/
theorem round_tensor_probe_Casimir_at_identity (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ)
    (u v : Amb n) :
    let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F (1 : TensorRotationGroup n) =
      ⟪u,(roughLapTensor V x +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x)) v⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let H := fun i j => tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x
  have he (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv (F ∘ rotationPath e p (1 : TensorRotationGroup n))) 0 = L (H p.1 p.2) := by
    unfold rotationPath
    simp only [mul_one]
    exact coordinateRotation_tensorProbe_deriv2 (e p.1) (e p.2) x u v hV
  change rotationLaplacian e n F (1 : TensorRotationGroup n) = _
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hSum : (∑ i, ∑ j, L (H i j)) = L (∑ i, ∑ j, H i j) := by simp only [map_sum]
  change (1/(2*(n : ℝ))) * (∑ i, ∑ j, L (H i j)) = _
  rw [hSum, ← smul_eq_mul, ← map_smul]
  change L ((1/(2*(n : ℝ))) • (∑ i, ∑ j, H i j)) = _
  rw [tensorRotation_generator_rough hn hV hTan hx hSym]
  rfl

/-- The time derivative at zero is identified for tensor probes in the
polynomial coefficient class of the actual compact group law. -/
theorem round_tensor_heat_derivative_at_zero_polynomial_probe (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ)
    (u v : Amb n)
    (hPoly : (fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ) ∈
      RotationPolynomial (EuclideanSpace.basisFun (Fin (n+2)) ℝ)) :
    HasDerivWithinAt
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,(roughLapTensor V x +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x)) v⟫_ℝ
      (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P (t : ℝ) := tensorHeatLaw n hn (Real.toNNReal t)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  have hD := rotationMoment_hasDerivWithinAt e (show 0 < (n : ℝ) by exact_mod_cast hn) hPoly
    (show (0 : ℝ) ≤ 0 from le_rfl)
  have hEq : (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) =
      fun t => ∫ g, F g ∂P t := by
    funext t
    exact (L.integral_comp_comm (rotateTensor_integrable hn _ hV.continuous x)).symm
  rw [hEq]
  have hD' : HasDerivWithinAt (fun t => ∫ g, F g ∂P t)
      (∫ g, rotationLaplacian e n F g ∂P 0) (Ici 0) 0 := hD
  have hZ : P 0 = Measure.dirac (1 : TensorRotationGroup n) := by
    unfold P
    rw [Real.toNNReal_zero, tensorHeatLaw_zero hn]
  rw [hZ, integral_dirac, round_tensor_probe_Casimir_at_identity hn hV hTan hx hSym] at hD'
  exact hD'

/-- The time generator at every nonnegative time for tensor probes in
the polynomial coordinate class. The integrand is the rotation of the
intrinsic rough Laplacian plus the explicit isotropic correction. -/
theorem round_tensor_heat_derivative_polynomial_probe (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    (hSym : ∀ z, ‖z‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V z b⟫_ℝ = ⟪b,V z a⟫_ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (u v : Amb n)
    (hPoly : (fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ) ∈
      RotationPolynomial (EuclideanSpace.basisFun (Fin (n+2)) ℝ)) :
    let T := fun z => roughLapTensor V z +
      (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V z).toLinearMap • proj z - ((n : ℝ)+1) • V z)
    HasDerivWithinAt (fun r : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal r) V x v⟫_ℝ)
      ⟪u,tensorRotationHeat hn (Real.toNNReal t) T x v⟫_ℝ (Ici 0) t := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let P (r : ℝ) := tensorHeatLaw n hn (Real.toNNReal r)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let T := fun z => roughLapTensor V z +
    (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V z).toLinearMap • proj z - ((n : ℝ)+1) • V z)
  have hD := rotationMoment_hasDerivWithinAt e (show 0 < (n : ℝ) by exact_mod_cast hn) hPoly ht
  have hEq : (fun r : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal r) V x v⟫_ℝ) =
      fun r => ∫ g, F g ∂P r := by
    funext r
    exact (L.integral_comp_comm (rotateTensor_integrable hn _ hV.continuous x)).symm
  change HasDerivWithinAt _ ⟪u,tensorRotationHeat hn (Real.toNNReal t) T x v⟫_ℝ (Ici 0) t
  rw [hEq]
  have hD' : HasDerivWithinAt (fun r => ∫ g, F g ∂P r)
      (∫ g, rotationLaplacian e n F g ∂P t) (Ici 0) t := hD
  have hC : Continuous T := by
    let tr : End n →ₗ[ℝ] ℝ :=
      (LinearMap.trace ℝ (Amb n)).comp (ContinuousLinearMap.coeLM ℝ)
    have hTr : Continuous (fun z => LinearMap.trace ℝ (Amb n) (V z).toLinearMap) :=
      tr.continuous_of_finiteDimensional.comp hV.continuous
    have hT : Continuous (fun z => (LinearMap.trace ℝ (Amb n) (V z).toLinearMap) • proj z -
        ((n : ℝ)+1) • V z) :=
      (hTr.smul contDiff_proj.continuous).sub (hV.continuous.const_smul ((n : ℝ)+1))
    exact (roughLapTensor_contDiff hV).continuous.add (hT.const_smul (2/(n : ℝ)))
  apply hD'.congr_deriv
  rw [tensorRotationHeat_pair hn _ hC]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  let y := (g : End n) x
  let p := (g : End n) u
  let q := (g : End n) v
  let G := fun h : TensorRotationGroup n => ⟪p,rotateTensor h V y q⟫_ℝ
  have hy : ‖y‖ = Real.sqrt (n : ℝ) := (Unitary.norm_map g x).trans hx
  have hG (k : Fin (n+2) × Fin (n+2)) :
      F ∘ rotationPath e k g = G ∘ rotationPath e k 1 := by
    funext r
    have hm := rotateTensor_comp g (coordinateRotation (e k.1) (e k.2) r) V x
    simp only [Function.comp_apply, rotationPath, mul_one, F,G]
    rw [← hm,rotateTensor_pair]
  have hh : rotationLaplacian e n F g = rotationLaplacian e n G 1 := by
    unfold rotationLaplacian
    simp only [hG]
  rw [hh]
  exact round_tensor_probe_Casimir_at_identity hn hV hTan hy (hSym y hy) p q

end YauGap.Geometry
