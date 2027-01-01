module

public import Gap.Angular.RotationJointContinuity

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

@[expose] public section

namespace YauGap.Geometry

variable {n : ℕ}

private theorem tensorLieDerivative_parametric_contDiff
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) :
    ContDiff ℝ ∞ (Function.uncurry (fun x B => tensorLieDerivative K (fun y => W y B) x)) := by
  have hD : ContDiff ℝ ∞ (fun p : Amb n × End n => fderiv ℝ (fun y => W y p.2) p.1) := by
    apply contDiffOn_univ.mp
    have hh : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [univ_prod_univ] using hh.fderiv_left (n := ∞) isOpen_univ
  exact (((hD.clm_apply (K.contDiff.comp contDiff_fst)).add
    (hW.mul contDiff_const)).sub (contDiff_const.mul hW))

private theorem tensorLieDerivative_avg (hn : 0 < n) (t : NNReal)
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

set_option maxHeartbeats 400000 in
private theorem tensorLieDerivative_second_avg (hn : 0 < n) (t : NNReal)
    {W : Amb n → End n → End n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (K : End n) (x : Amb n) :
    tensorLieDerivative K
      (tensorLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n) ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, tensorLieDerivative K (tensorLieDerivative K (fun y => W y (g : End n))) x
        ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → End n := fun x T => tensorLieDerivative K (fun y => W y T) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := tensorLieDerivative_parametric_contDiff hW K
  have h1 := funext (tensorLieDerivative_avg hn t (W := W) hW K)
  rw [h1]
  exact tensorLieDerivative_avg hn t (W := U) hU K x

set_option maxHeartbeats 550000 in
theorem tensorCasimirField_joint_continuous (hn : 0 < n) {V : Amb n → End n}
    (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n ↦ tensorCasimirField (tensorRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  let W (x : Amb n) (g : End n) := g.adjoint * V (g x) * g
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rotationTensor_contDiff_param hV
  have hEach (K : End n) : Continuous (fun p : ℝ × Amb n ↦
      tensorLieDerivative K (tensorLieDerivative K (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
    let F := fun x g ↦ tensorLieDerivative K (tensorLieDerivative K (fun y ↦ W y g)) x
    have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
      tensorLieDerivative_parametric_contDiff (tensorLieDerivative_parametric_contDiff hW K) K
    let arg : Amb n × TensorRotationGroup n → Amb n × End n := fun p ↦ (p.1,(p.2 : End n))
    have hCo : Continuous (fun g : TensorRotationGroup n ↦ (g : End n)) := continuous_subtypeVal
    have hArg : Continuous arg := continuous_fst.prodMk (hCo.comp continuous_snd)
    have hh : Continuous (fun p : Amb n × TensorRotationGroup n ↦ F p.1 (p.2 : End n)) :=
      (hF.continuous.comp hArg : Continuous (Function.uncurry F ∘ arg))
    have he (p : ℝ × Amb n) :
      tensorLieDerivative K (tensorLieDerivative K (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
        ∫ g : TensorRotationGroup n, F p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
      tensorLieDerivative_second_avg hn (Real.toNNReal p.1) hW K p.2
    rw [funext he]
    exact rotation_integral_joint_continuous hn hh
  unfold tensorCasimirField
  dsimp only
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j ↦ planeKilling (b i) (b j)
  exact (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    hEach (K i j)).const_smul (1/(2*(n : ℝ)))

end YauGap.Geometry
