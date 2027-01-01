module

public import Gap.Selection.RotationTensorWeightedGreen
public import Gap.Selection.RotationHeatCasimirJets
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem tensorLieDerivative_time_derivative {U : ℝ → Amb n → End n} {P : Amb n → End n}
    {r : ℝ} {x : Amb n} (K : End n)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => tensorLieDerivative K (U s) x) (tensorLieDerivative K P x) r := by
  let A : (Amb n →L[ℝ] End n) →L[ℝ] End n := ContinuousLinearMap.apply ℝ (End n) (K x)
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  let L := C.flip K
  let M := C K
  have hA : HasDerivAt (fun s => A (fderiv ℝ (U s) x)) (A (fderiv ℝ P x)) r := by
    have hAt : HasFDerivAt (⇑A) A (fderiv ℝ (U r) x) :=
      ContinuousLinearMap.hasFDerivAt A (x := fderiv ℝ (U r) x)
    exact hAt.comp_hasDerivAt r (f := fun s => fderiv ℝ (U s) x) hD
  have hL := L.hasFDerivAt.comp_hasDerivAt r hU
  have hM := M.hasFDerivAt.comp_hasDerivAt r hU
  exact (hA.fun_add hL).fun_sub hM

theorem rotationTensorJet_time_derivative {U : ℝ → Amb n → End n} {P : Amb n → End n}
    {r : ℝ} {x : Amb n}
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => rotationTensorJet (U s) x) (rotationTensorJet P x) r := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => TensorCoordinates n)).symm
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let c := Real.sqrt (1/(2*(n : ℝ)))
  have h (p : RotationPlanes n) :
      HasDerivAt (fun s => c • J (tensorLieDerivative (coordinateKilling p) (U s) x))
        (c • J (tensorLieDerivative (coordinateKilling p) P x)) r :=
    (J.hasFDerivAt.comp_hasDerivAt r (tensorLieDerivative_time_derivative _ hU hD)).const_smul c
  have he := hasDerivAt_pi.mpr h
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r he

theorem rotationTensorJet_joint_continuous {U : ℝ → Amb n → End n}
    (hU : Continuous (Function.uncurry U))
    (hD : Continuous (fun p : ℝ × Amb n => fderiv ℝ (U p.1) p.2)) :
    Continuous (fun p : ℝ × Amb n => rotationTensorJet (U p.1) p.2) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => TensorCoordinates n)).symm
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  let c := Real.sqrt (1/(2*(n : ℝ)))
  apply E.continuous.comp
  apply continuous_pi
  intro p
  let K := coordinateKilling p
  let C := ContinuousLinearMap.compL ℝ (Amb n) (Amb n) (Amb n)
  have hA := hD.clm_apply (K.continuous.comp continuous_snd)
  have hL := (C.flip K).continuous.comp hU
  have hM := (C K).continuous.comp hU
  exact (J.continuous.comp ((hA.add hL).sub hM)).const_smul c

theorem rotationTensorJet_neg {V : Amb n → End n} (x : Amb n) :
    rotationTensorJet (fun y => -V y) x = -rotationTensorJet V x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  let J : End n →L[ℝ] TensorCoordinates n := Geometry.tensorCoordinates.toContinuousLinearMap
  change c • J (tensorLieDerivative K (fun y => -V y) x) =
    -(c • J (tensorLieDerivative K V x))
  have he : tensorLieDerivative K (fun y => -V y) x = -(tensorLieDerivative K V x) := by
    unfold tensorLieDerivative
    have hN : fderiv ℝ (fun y => -V y) x = -fderiv ℝ V x := fderiv_neg (f := V) (x := x)
    rw [hN]
    ext1 u
    change (-fderiv ℝ V x (K x) u + -V x (K u)) - K (-V x u) =
      -(fderiv ℝ V x (K x) u + V x (K u) - K (V x u))
    rw [map_neg]
    abel
  rw [he,map_neg,smul_neg]

end YauGap.Selection
