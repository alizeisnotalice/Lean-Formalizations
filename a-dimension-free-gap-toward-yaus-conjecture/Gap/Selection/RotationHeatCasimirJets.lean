module

public import Gap.Selection.RotationHeatCasimirTime
public import Gap.Geometry.RoughHeatJointJets
public import Gap.Geometry.TensorRoughDivergence

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem tensorCasimirHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → End n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (tensorCasimirField (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let W := fun x (T : End n) => T.adjoint * V (T x) * T
  let H i j x T := tensorLieDerivative (K i j) (tensorLieDerivative (K i j) (fun y => W y T)) x
  let D x T := (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j x T
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rotationTensor_contDiff_param hV
  have hH (i j) : ContDiff ℝ ∞ (Function.uncurry (H i j)) :=
    tensorLieDerivative_smooth_family (tensorLieDerivative_smooth_family hW (K i j)) (K i j)
  have hD : ContDiff ℝ ∞ (Function.uncurry D) := by
    change ContDiff ℝ ∞ (fun p : Amb n × End n => (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j p.1 p.2)
    exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => hH i j).const_smul _
  have he (r : ℝ) : tensorCasimirField (tensorRotationHeat hn (Real.toNNReal r) V) =
      fun x => ∫ g : TensorRotationGroup n, D x (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal r) := by
    funext x
    have hi (i j) : Integrable (fun g : TensorRotationGroup n => H i j x (g : End n))
        (tensorHeatLaw n hn (Real.toNNReal r)) := by
      have hP : Continuous (fun T : End n => (x,T)) := continuous_const.prodMk continuous_id
      have hc : Continuous (fun T : End n => H i j x T) :=
        Continuous.comp (g := Function.uncurry (H i j)) (f := fun T : End n => (x,T)) (hH i j).continuous hP
      exact (hc.comp continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSum : (∫ g : TensorRotationGroup n, ∑ i, ∑ j, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r)) =
      ∑ i, ∑ j, ∫ g : TensorRotationGroup n, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r) := by
      rw [integral_finsetSum Finset.univ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum Finset.univ (fun j _ => hi i j)
    change _ = ∫ g : TensorRotationGroup n, (1/(2*(n : ℝ))) • (∑ i, ∑ j, H i j x (g : End n))
      ∂tensorHeatLaw n hn (Real.toNNReal r)
    rw [integral_smul,hSum]
    change (1/(2*(n : ℝ))) • (∑ i, ∑ j, tensorLieDerivative (K i j)
      (tensorLieDerivative (K i j) (tensorRotationHeat hn (Real.toNNReal r) V)) x) =
      (1/(2*(n : ℝ))) • (∑ i, ∑ j, ∫ g : TensorRotationGroup n, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r))
    apply congrArg (fun T : End n => (1/(2*(n : ℝ))) • T)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact tensorLieDerivative_second_rotation_integral hn (Real.toNNReal r) (W := W) hW (K i j) x
  let U : Amb n × End n → Amb n →L[ℝ] End n := fun p => fderiv ℝ (fun y => D y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry D) (univ ×ˢ univ) := hD.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (tensorCasimirField (tensorRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1) := by
    rw [he]
    exact (rotationHeat_fderiv hn (Real.toNNReal p.1) hD p.2).fderiv
  simp_rw [hEq]
  exact tensorHeatLaw_integral_joint_continuous hn (hU.continuous.comp hi)

end YauGap.Selection
