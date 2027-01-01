module

public import Gap.Geometry.VectorRoughLaplacian
public import Gap.Geometry.TensorHeatSmoothGenerator
public import Gap.Geometry.TensorHeatTimeContinuity

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem rotateVector_comp (g h : TensorRotationGroup n) (Y : Amb n → Amb n) (x : Amb n) :
    rotateVector g (rotateVector h Y) x = rotateVector (h*g) Y x := by
  simp only [rotateVector,Submonoid.coe_mul,star_mul]
  rfl

theorem coordinateRotation_vector_derivative (a b x : Amb n) {Y : Amb n → Amb n}
    (hY : ContDiff ℝ ∞ Y) (s : ℝ) :
    HasDerivAt (fun t => rotateVector (coordinateRotation a b t) Y x)
      (rotateVector (coordinateRotation a b s) (vectorLieDerivative (planeKilling a b) Y) x) s := by
  let g := coordinateRotation a b s
  let M : End n := (star g : End n)
  let y := (g : End n) x
  have hD := M.hasFDerivAt.comp_hasDerivAt 0 (coordinateRotation_vector_derivative_zero a b y hY)
  have hInner : HasDerivAt (fun t : ℝ => t-s) (1-0) s :=
    (hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hd := hD.scomp_of_eq s hInner (show (0 : ℝ) = s-s from (sub_self s).symm)
  have hE : (fun t => rotateVector (coordinateRotation a b t) Y x) =
      fun t => M (rotateVector (coordinateRotation a b (t-s)) Y y) := by
    funext t
    change rotateVector (coordinateRotation a b t) Y x =
      rotateVector g (rotateVector (coordinateRotation a b (t-s)) Y) x
    rw [rotateVector_comp,← coordinateRotation_add,sub_add_cancel]
  rw [hE]
  change HasDerivAt (fun t => M (rotateVector (coordinateRotation a b (t-s)) Y y))
    ((1-0 : ℝ) • M (vectorLieDerivative (planeKilling a b) Y y)) s at hd
  simp only [sub_zero,one_smul] at hd
  exact hd

theorem coordinateRotation_vectorProbe_deriv2 (a b x v : Amb n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    deriv (deriv (fun t => ⟪v,rotateVector (coordinateRotation a b t) Y x⟫_ℝ)) 0 =
      ⟪v,vectorLieDerivative (planeKilling a b) (vectorLieDerivative (planeKilling a b) Y) x⟫_ℝ := by
  let K := planeKilling a b
  let L := innerSL ℝ v
  have hEq : deriv (fun t => ⟪v,rotateVector (coordinateRotation a b t) Y x⟫_ℝ) =
      fun t => L (rotateVector (coordinateRotation a b t) (vectorLieDerivative K Y) x) := by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_vector_derivative a b x hY t)).deriv
  rw [hEq]
  have hD := coordinateRotation_vector_derivative_zero a b x (vectorLieDerivative_contDiff K hY)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hD).deriv

theorem round_vector_probe_Casimir_at_identity {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (x v : Amb n) :
    let F := fun g : TensorRotationGroup n => ⟪v,rotateVector g Y x⟫_ℝ
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F 1 =
      ⟪v,vectorCasimirField Y x⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let F := fun g : TensorRotationGroup n => ⟪v,rotateVector g Y x⟫_ℝ
  let L := innerSL ℝ v
  let H := fun i j => vectorLieDerivative (K i j) (vectorLieDerivative (K i j) Y) x
  have he (p : Fin (n+2) × Fin (n+2)) :
      deriv (deriv (F ∘ rotationPath e p (1 : TensorRotationGroup n))) 0 = L (H p.1 p.2) := by
    unfold rotationPath
    simp only [mul_one]
    exact coordinateRotation_vectorProbe_deriv2 (e p.1) (e p.2) x v hY
  change rotationLaplacian e n F (1 : TensorRotationGroup n) = _
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hSum : (∑ i, ∑ j, L (H i j)) = L (∑ i, ∑ j, H i j) := by simp only [map_sum]
  change (1/(2*(n : ℝ))) * (∑ i, ∑ j, L (H i j)) = _
  rw [hSum,← smul_eq_mul,← map_smul]
  rfl

theorem continuous_rotateVector {Y : Amb n → Amb n} (hY : Continuous Y) (x : Amb n) :
    Continuous (fun g : TensorRotationGroup n => rotateVector g Y x) := by
  have hc : Continuous (fun g : TensorRotationGroup n => (g : End n)) := continuous_subtypeVal
  have hs : Continuous (fun g : TensorRotationGroup n => (star g : End n)) :=
    (ContinuousLinearMap.adjoint : End n ≃ₗᵢ[ℝ] End n).continuous.comp hc
  exact hs.clm_apply (hY.comp (hc.clm_apply continuous_const))

theorem rotateVector_integrable (hn : 0 < n) (t : NNReal)
    {Y : Amb n → Amb n} (hY : Continuous Y) (x : Amb n) :
    Integrable (fun g : TensorRotationGroup n => rotateVector g Y x) (tensorHeatLaw n hn t) :=
  (continuous_rotateVector hY x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Actual one-form rotation heat has its first derivative in the
physical vector Casimir, with the rough formula available on tangent sections. -/
theorem round_vector_heat_derivative_at_zero (hn : 0 < n)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) (x v : Amb n) :
    HasDerivWithinAt (fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ)
      ⟪v,vectorCasimirField Y x⟫_ℝ (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := innerSL ℝ v
  let f := fun T : End n => L (T.adjoint (Y (T x)))
  let F := fun g : TensorRotationGroup n => ⟪v,rotateVector g Y x⟫_ℝ
  have hf₀ : ContDiff ℝ ∞ (fun T : End n => T.adjoint (Y (T x))) :=
    (rotationVector_contDiff_param hY).comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 2 f := (L.contDiff.comp hf₀).of_le (by simp)
  have hd := rotationHeat_derivative_smooth_probe_at_zero hn hf
  change HasDerivWithinAt (fun t => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n F 1) (Ici 0) 0 at hd
  rw [round_vector_probe_Casimir_at_identity hY x v] at hd
  have hEq : (fun t : ℝ => ⟪v,vectorRotationHeat hn (Real.toNNReal t) Y x⟫_ℝ) =
      fun t => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t) := by
    funext t
    exact (L.integral_comp_comm (rotateVector_integrable hn _ hY.continuous x)).symm
  rwa [hEq]

end YauGap.Recovery
