module

public import Gap.Geometry.TensorHeatTaylorPolynomial

/-! # The true infinitesimal heat generator on every smooth spherical tensor probe -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace NormedSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

noncomputable local instance : NormedAlgebra ℚ (End n) := .restrictScalars ℚ ℝ (End n)

theorem coordinateRotation_ambient_deriv (a b : Amb n) (t : ℝ) :
    HasDerivAt (fun r => (coordinateRotation a b r : End n))
      ((coordinateRotation a b t : End n) * planeKilling a b) t := by
  change HasDerivAt (fun r : ℝ => exp (r • planeKilling a b))
    (exp (t • planeKilling a b) * planeKilling a b) t
  exact hasDerivAt_exp_smul_const (planeKilling a b : End n) t

theorem rotationLaplacian_quadraticJet_at_identity {f : End n → ℝ} (hf : ContDiff ℝ 2 f) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    rotationLaplacian e n (fun g : TensorRotationGroup n => quadraticJet f 1 (g : End n)) 1 =
      rotationLaplacian e n (fun g : TensorRotationGroup n => f (g : End n)) 1 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let Q := quadraticJet f (1 : End n)
  change rotationLaplacian e n (fun g : TensorRotationGroup n => Q (g : End n)) 1 = _
  unfold rotationLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  let a := e p.1
  let b := e p.2
  let K := planeKilling a b
  let γ := fun t => (coordinateRotation a b t : End n)
  let v := fun t => γ t * K
  have hγ0 : γ 0 = 1 := congrArg (fun g : TensorRotationGroup n => (g : End n))
    (coordinateRotation_zero a b)
  have hγ (t : ℝ) : HasDerivAt γ (v t) t := coordinateRotation_ambient_deriv a b t
  have hv := (hγ 0).mul_const K
  have hQF := quadraticJet_comp_second_eq hf hγ0 hγ hv
  have he (t : ℝ) : ((rotationPath e p (1 : TensorRotationGroup n)) t : End n) = γ t := by
    unfold rotationPath γ a b
    rw [mul_one]
  have hEqQ : (fun g : TensorRotationGroup n => Q (g : End n)) ∘ rotationPath e p 1 = Q ∘ γ :=
    funext fun t => congrArg Q (he t)
  have hEqF : (fun g : TensorRotationGroup n => f (g : End n)) ∘ rotationPath e p 1 = f ∘ γ :=
    funext fun t => congrArg f (he t)
  change deriv (deriv ((fun g : TensorRotationGroup n => Q (g : End n)) ∘ rotationPath e p 1)) 0 =
    deriv (deriv ((fun g : TensorRotationGroup n => f (g : End n)) ∘ rotationPath e p 1)) 0
  rw [hEqQ,hEqF]
  exact hQF

theorem rotationHeat_derivative_smooth_probe_at_zero (hn : 0 < n)
    {f : End n → ℝ} (hf : ContDiff ℝ 2 f) :
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let F := fun g : TensorRotationGroup n => f (g : End n)
    HasDerivWithinAt
      (fun t : ℝ => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t))
      (rotationLaplacian e n F 1) (Ici 0) 0 := by
  let F := fun g : TensorRotationGroup n => f (g : End n)
  let Q := fun g : TensorRotationGroup n => quadraticJet f 1 (g : End n)
  have hF : Continuous F := hf.continuous.comp continuous_subtypeVal
  have hQ := rotationPolynomial_quadraticJet f
  have hd := rotationHeat_derivative_of_quadratic_match hn hF hQ (quadraticJet_matches_rotation f hf)
  rw [rotationLaplacian_quadraticJet_at_identity hf] at hd
  exact hd

/-- The true heat derivative at zero on every smooth symmetric tangent
tensor, tested by an arbitrary scalar coefficient of its endomorphism. -/
theorem round_tensor_heat_derivative_at_zero (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ)
    (u v : Amb n) :
    HasDerivWithinAt
      (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ)
      ⟪u,(roughLapTensor V x +
        (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x)) v⟫_ℝ
      (Ici 0) 0 := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let L := (innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Amb n) v)
  let f := fun T : End n => L (T.adjoint * V (T x) * T)
  let F := fun g : TensorRotationGroup n => ⟪u,rotateTensor g V x v⟫_ℝ
  have hS : ContDiff ℝ ∞ (fun T : End n => T.adjoint * V (T x) * T) :=
    (rotationTensor_contDiff_param hV).comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ 2 f := (L.contDiff.comp hS).of_le (by simp)
  have h := rotationHeat_derivative_smooth_probe_at_zero hn hf
  have hF : (fun g : TensorRotationGroup n => f (g : End n)) = F := by
    rfl
  change HasDerivWithinAt (fun t => ∫ g, f (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n (fun g : TensorRotationGroup n => f (g : End n)) 1) (Ici 0) 0 at h
  rw [hF, round_tensor_probe_Casimir_at_identity hn hV hTan hx hSym u v] at h
  have hEq : (fun t : ℝ => ⟪u,tensorRotationHeat hn (Real.toNNReal t) V x v⟫_ℝ) =
      fun t => ∫ g, F g ∂tensorHeatLaw n hn (Real.toNNReal t) := by
    funext t
    exact (L.integral_comp_comm (rotateTensor_integrable hn _ hV.continuous x)).symm
  rw [hEq]
  exact h

end YauGap.Geometry
