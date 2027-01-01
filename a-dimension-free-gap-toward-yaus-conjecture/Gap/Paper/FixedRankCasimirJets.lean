module

public import Gap.Paper.FixedRankTimeFTC
public import Gap.Selection.HeatPrimitiveMixedDerivative

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Interval

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fixedRankCasimirHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K := fun i j => planeKilling (e i) (e j)
  let W := fun x (T : End n) => fixedRankPullback T (V (T x))
  let H i j x T := fixedRankLieDerivative (K i j) (fixedRankLieDerivative (K i j) (fun y => W y T)) x
  let D x T := (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j x T
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := fixedRankPullback_contDiff_param hV
  have hH (i j) : ContDiff ℝ ∞ (Function.uncurry (H i j)) :=
    fixedRankLieDerivative_smooth_family (K i j) (fixedRankLieDerivative_smooth_family (K i j) hW)
  have hD : ContDiff ℝ ∞ (Function.uncurry D) := by
    change ContDiff ℝ ∞ (fun p : Amb n × End n => (1/(2*(n : ℝ))) • ∑ i, ∑ j, H i j p.1 p.2)
    exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ => hH i j).const_smul _
  have he (r : ℝ) : fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal r) V) =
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
    change (1/(2*(n : ℝ))) • (∑ i, ∑ j, fixedRankLieDerivative (K i j)
      (fixedRankLieDerivative (K i j) (fixedRankRotationHeat hn (Real.toNNReal r) V)) x) =
      (1/(2*(n : ℝ))) • (∑ i, ∑ j, ∫ g : TensorRotationGroup n, H i j x (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal r))
    apply congrArg (fun T : FixedRank n k => (1/(2*(n : ℝ))) • T)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact fixedRankLieDerivative_second_rotation_integral hn (Real.toNNReal r) (K i j) (W := W) hW x
  let U : Amb n × End n → Amb n →L[ℝ] FixedRank n k := fun p => fderiv ℝ (fun y => D y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry D) (univ ×ˢ univ) := hD.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g) ∂tensorHeatLaw n hn (Real.toNNReal p.1) := by
    rw [he]
    exact (rotationHeat_fderiv hn (Real.toNNReal p.1) hD p.2).fderiv
  simp_rw [hEq]
  exact tensorHeatLaw_integral_joint_continuous hn (hU.continuous.comp hi)


set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem fixedRankHeat_fderiv_time_derivative (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) {r : ℝ} (hr : 0 < r) (x : Amb n) :
    let W := fun l => fixedRankRotationHeat hn (Real.toNNReal l) V
    HasDerivAt (fun l => fderiv ℝ (W l) x) (fderiv ℝ (fixedRankCasimir (W r)) x) r := by
  let W l := fixedRankRotationHeat hn (Real.toNNReal l) V
  let G l := fixedRankCasimir (W l)
  have hGc : Continuous (Function.uncurry G) := fixedRankCasimir_heat_joint_continuous hn hV
  have hGj : Continuous (fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) :=
    fixedRankCasimirHeat_fderiv_joint_continuous hn hV
  have hg (l : ℝ) : Differentiable ℝ (G l) :=
    (fixedRankCasimir_contDiff (fixedRankRotationHeat_contDiff hn _ hV)).differentiable (by simp)
  let flip : Amb n × ℝ → ℝ × Amb n := Prod.swap
  have hFlip : Continuous flip := continuous_swap
  have hG : Continuous (fun p : Amb n × ℝ => G p.2 p.1) :=
    Continuous.comp (g := Function.uncurry G) (f := flip) hGc hFlip
  have hGd : Continuous (fun p : Amb n × ℝ => fderiv ℝ (G p.2) p.1) :=
    Continuous.comp (g := fun p : ℝ × Amb n => fderiv ℝ (G p.1) p.2) (f := flip) hGj hFlip
  exact hasDerivAt_fderiv_of_time_primitive (W := W) (G := G) (hV.differentiable (by simp))
    hg hG hGd (fun l hl y => fixedRankHeat_timeFTC hn hV y hl) hr x



private theorem fixedRankSmoothFamily_fderiv_joint_continuous (hn : 0 < n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : Amb n → End n → F} (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    Continuous (fun p : ℝ × Amb n =>
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2) := by
  let U : Amb n × End n → Amb n →L[ℝ] F :=
    fun p => fderiv ℝ (fun y => W y p.2) p.1
  have hU : ContDiff ℝ ∞ U := by
    apply contDiffOn_univ.mp
    have h : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [U,univ_prod_univ] using h.fderiv_left (n := ∞) isOpen_univ
  let i : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hi : Continuous i := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have h := tensorHeatLaw_integral_joint_continuous (F := Amb n →L[ℝ] F) hn (hU.continuous.comp hi)
  have hEq (p : ℝ × Amb n) :
      fderiv ℝ (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1)) p.2 =
      ∫ g : TensorRotationGroup n, (U ∘ i) (p.2,g)
        ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    (rotationHeat_fderiv hn (Real.toNNReal p.1) hW p.2).fderiv
  simp_rw [hEq]
  exact h

theorem fixedRankRotationHeat_fderiv_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fderiv ℝ (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2) :=
  fixedRankSmoothFamily_fderiv_joint_continuous hn
    (W := fun x T => fixedRankPullback T (V (T x))) (fixedRankPullback_contDiff_param hV)

end YauGap.Selection
