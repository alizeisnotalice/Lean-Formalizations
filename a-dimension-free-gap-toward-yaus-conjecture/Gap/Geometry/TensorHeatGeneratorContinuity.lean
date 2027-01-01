module

public import Gap.Geometry.TensorHeatTimeContinuity

/-! # Continuity of the spatial rotation generator along the genuine heat flow -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

private theorem tensorLieDerivative_family_contDiff
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) :
    ContDiff ℝ ∞ (Function.uncurry (fun x B => tensorLieDerivative K (fun y => W y B) x)) := by
  have hD : ContDiff ℝ ∞ (fun p : Amb n × End n => fderiv ℝ (fun y => W y p.2) p.1) := by
    apply contDiffOn_univ.mp
    have hh : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [univ_prod_univ] using hh.fderiv_left (n := ∞) isOpen_univ
  exact (((hD.clm_apply (K.contDiff.comp contDiff_fst)).add
    (hW.mul contDiff_const)).sub (contDiff_const.mul hW))

private theorem tensorLieDerivative_integral (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (K : End n) (x : Amb n) :
    tensorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t) x =
      ∫ g : TensorRotationGroup n,
        tensorLieDerivative K (fun y => W y (g : End n)) x ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let D := fun g : TensorRotationGroup n => fderiv ℝ (fun y => W y (g : End n)) x
  let F := fun g : TensorRotationGroup n => W x (g : End n)
  let A := ContinuousLinearMap.apply ℝ (End n) (K x)
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L : End n →L[ℝ] End n := C.flip K
  let M : End n →L[ℝ] End n := C K
  have hD := rotationHeat_fderiv hn t hW x
  have hiD := rotationHeat_fderiv_integrable (F := End n) (k := W) hn t hW x
  have hC : Continuous (W x) := hW.continuous.comp (continuous_const.prodMk continuous_id)
  have hiF : Integrable F μ := (rotationHeat_compact_param hn t).integrable hC
  unfold tensorLieDerivative
  rw [hD.fderiv]
  change A (∫ g, D g ∂μ) + L (∫ g, F g ∂μ) - M (∫ g, F g ∂μ) =
    ∫ g, A (D g) + L (F g) - M (F g) ∂μ
  rw [← A.integral_comp_comm hiD, ← L.integral_comp_comm hiF, ← M.integral_comp_comm hiF]
  have hA := A.integrable_comp hiD
  have hL := L.integrable_comp hiF
  have hM := M.integrable_comp hiF
  symm
  calc
    _ = (∫ g, A (D g) + L (F g) ∂μ) - ∫ g, M (F g) ∂μ := integral_sub (hA.add hL) hM
    _ = _ := by rw [integral_add hA hL]

/-- The fixed-coordinate differential action of the rotation Casimir on a
smooth ambient tensor, evaluated at a point. -/
def tensorCasimirField (V : Amb n → End n) (x : Amb n) : End n :=
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  (1/(2*(n : ℝ))) • (∑ i, ∑ j, tensorLieDerivative (K i j) (tensorLieDerivative (K i j) V) x)

theorem tensorCasimirField_eq_rough (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentRoundTensor V) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) (hSym : ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ) :
    tensorCasimirField V x = roughLapTensor V x +
      (2/(n : ℝ)) • (LinearMap.trace ℝ (Amb n) (V x).toLinearMap • proj x - ((n : ℝ)+1) • V x) :=
  tensorRotation_generator_rough hn hV hTan hx hSym

set_option maxHeartbeats 400000 in
private theorem tensorLieDerivative_second_integral (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) (x : Amb n) :
    tensorLieDerivative K
      (tensorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, tensorLieDerivative K (tensorLieDerivative K (fun y => W y (g : End n))) x
        ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => W y T) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := tensorLieDerivative_family_contDiff hW K
  have h1 := funext (tensorLieDerivative_integral hn t (W := W) hW K)
  rw [h1]
  exact tensorLieDerivative_integral hn t (W := U) hU K x

/-- Natural Lie derivatives of a smooth family remain jointly smooth. -/
theorem tensorLieDerivative_smooth_family {W : Amb n → End n → End n}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) :
    ContDiff ℝ ∞ (Function.uncurry (fun x B => tensorLieDerivative K (fun y => W y B) x)) :=
  tensorLieDerivative_family_contDiff hW K

/-- The second Lie derivative commutes with the integral of a smooth family
over the actual compact rotation law. -/
theorem tensorLieDerivative_second_rotation_integral (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) (x : Amb n) :
    tensorLieDerivative K
      (tensorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n,
        tensorLieDerivative K (tensorLieDerivative K (fun y => W y (g : End n))) x ∂tensorHeatLaw n hn t :=
  tensorLieDerivative_second_integral hn t hW K x

private theorem tensorLieDerivative_second_average_time_continuous (hn : 0 < n) (K : End n)
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (x : Amb n) :
    Continuous (fun t : ℝ =>
      tensorLieDerivative K (tensorLieDerivative K (fun y =>
        ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t))) x) := by
  let U : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => W y T) x
  let U' : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => U y T) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := tensorLieDerivative_family_contDiff (W := W) hW K
  have hU' : ContDiff ℝ ∞ (Function.uncurry U') := tensorLieDerivative_family_contDiff (W := U) hU K
  let arg : TensorRotationGroup n → Amb n × End n := fun g => (x,(g : End n))
  have hArg : Continuous arg := continuous_const.prodMk continuous_subtypeVal
  have hC0 : Continuous (Function.uncurry U') := hU'.continuous
  have hC : Continuous (fun g : TensorRotationGroup n => U' x (g : End n)) :=
    Continuous.comp (g := Function.uncurry U') (f := arg) hC0 hArg
  let F : ℝ → End n := fun t => tensorLieDerivative K (tensorLieDerivative K (fun y =>
    ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t))) x
  let G : ℝ → End n := fun t =>
    ∫ g : TensorRotationGroup n, U' x (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal t)
  have hEq : F = G :=
    funext fun t => tensorLieDerivative_second_integral hn (Real.toNNReal t) (W := W) hW K x
  have hG : Continuous G := tensorHeatLaw_integral_continuous (F := End n) hn hC
  change Continuous F

  exact hEq.symm ▸ hG

theorem tensorLieDerivative_second_heat_time_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    Continuous (fun t : ℝ =>
      tensorLieDerivative K (tensorLieDerivative K (tensorRotationHeat hn (Real.toNNReal t) V)) x) :=
  tensorLieDerivative_second_average_time_continuous hn K
    (W := fun x T => T.adjoint * V (T x) * T) (rotationTensor_contDiff_param hV) x

theorem tensorCasimirField_heat_time_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    Continuous (fun t : ℝ => tensorCasimirField (tensorRotationHeat hn (Real.toNNReal t) V) x) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  change Continuous (fun t : ℝ => (1/(2*(n : ℝ))) • ∑ i, ∑ j, tensorLieDerivative (planeKilling (e i) (e j))
    (tensorLieDerivative (planeKilling (e i) (e j)) (tensorRotationHeat hn (Real.toNNReal t) V)) x)
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    tensorLieDerivative_second_heat_time_continuous hn _ hV x).const_smul (1/(2*(n : ℝ)))

end YauGap.Geometry
