module

public import Gap.Geometry.RankThreeHeatPDE
public import Gap.Geometry.TensorHeatDifferentiation

/-! # Closed joint space–time Lie jets of genuine three-tensor heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ}

theorem rankThreePair_add (T U : RankThree n) (a b c : Amb n) :
    rankThreePair (T+U) a b c = rankThreePair T a b c + rankThreePair U a b c := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  simp_rw [← hL]
  exact L.map_add T U

theorem rankThreePair_smul (r : ℝ) (T : RankThree n) (a b c : Amb n) :
    rankThreePair (r • T) a b c = r • rankThreePair T a b c := by
  obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
  simp_rw [← hL]
  exact L.map_smul r T

def rankThreeSlotCLM (K : End n) : RankThree n →L[ℝ] RankThree n :=
  let L : RankThree n →ₗ[ℝ] RankThree n :=
    { toFun := rankThreeSlot K
      map_add' := by
        intro T U
        apply rankThree_ext
        intro a b c
        change rankThreePair (rankThreeSlot K (T+U)) a b c =
          rankThreePair (rankThreeSlot K T+rankThreeSlot K U) a b c
        simp only [rankThreeSlot_pair,rankThreePair_add]
        ring
      map_smul' := by
        intro r T
        apply rankThree_ext
        intro a b c
        change rankThreePair (rankThreeSlot K (r • T)) a b c =
          rankThreePair (r • rankThreeSlot K T) a b c
        simp only [rankThreeSlot_pair,rankThreePair_smul,smul_eq_mul]
        ring }
  L.toContinuousLinearMap

theorem rankThreeLieDerivative_smooth_family (K : End n) {W : Amb n → End n → RankThree n}
    (hW : ContDiff ℝ ∞ (Function.uncurry W)) :
    ContDiff ℝ ∞ (Function.uncurry (fun x B => rankThreeLieDerivative K (fun y => W y B) x)) := by
  let D := fun p : Amb n × End n => fderiv ℝ (fun y => W y p.2) p.1
  have hD : ContDiff ℝ ∞ D := by
    apply contDiffOn_univ.mp
    have hs : ContDiffOn ℝ (∞+1) (Function.uncurry W) (univ ×ˢ univ) := hW.contDiffOn
    simpa only [D,univ_prod_univ] using hs.fderiv_left (n := ∞) isOpen_univ
  let A := fun p : Amb n × End n => K p.1
  have hA : ContDiff ℝ ∞ A := K.contDiff.comp contDiff_fst
  change ContDiff ℝ ∞ (fun p : Amb n × End n => D p (A p) + rankThreeSlotCLM K (W p.1 p.2))
  exact (hD.clm_apply hA).add ((rankThreeSlotCLM K).contDiff.comp hW)

theorem rankThreeLieDerivative_rotation_integral (hn : 0 < n) (t : NNReal) (K : End n)
    {W : Amb n → End n → RankThree n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (x : Amb n) :
    rankThreeLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
      ∂tensorHeatLaw n hn t) x =
      ∫ g : TensorRotationGroup n, rankThreeLieDerivative K (fun y => W y (g : End n)) x
        ∂tensorHeatLaw n hn t := by
  let μ := tensorHeatLaw n hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let U := fun g : TensorRotationGroup n => W x (g : End n)
  let D := fun g : TensorRotationGroup n => fderiv ℝ (fun y => W y (g : End n)) x
  let J := ContinuousLinearMap.apply ℝ (RankThree n) (K x)
  let S := rankThreeSlotCLM K
  let j : TensorRotationGroup n → Amb n × End n := fun g => (x,(g : End n))
  have hj : Continuous j := continuous_const.prodMk continuous_subtypeVal
  have hU : Continuous U := Continuous.comp (g := Function.uncurry W) (f := j) hW.continuous hj
  have hUi : Integrable U μ := hU.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDi : Integrable D μ := rotationHeat_fderiv_integrable hn t hW x
  have hF := (rotationHeat_fderiv hn t hW x).fderiv
  unfold rankThreeLieDerivative
  rw [hF]
  change J (∫ g, D g ∂μ) + S (∫ g, U g ∂μ) = ∫ g, J (D g)+S (U g) ∂μ
  rw [← J.integral_comp_comm hDi,← S.integral_comp_comm hUi,
    integral_add (J.integrable_comp hDi) (S.integrable_comp hUi)]

theorem rankThreeLieDerivative_second_rotation_integral (hn : 0 < n) (t : NNReal) (K : End n)
    {W : Amb n → End n → RankThree n} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (x : Amb n) :
    rankThreeLieDerivative K
      (rankThreeLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, rankThreeLieDerivative K
        (rankThreeLieDerivative K (fun y => W y (g : End n))) x ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → RankThree n := fun x B => rankThreeLieDerivative K (fun y => W y B) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := rankThreeLieDerivative_smooth_family K hW
  have he : rankThreeLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
      ∂tensorHeatLaw n hn t) = fun x => ∫ g : TensorRotationGroup n, U x (g : End n) ∂tensorHeatLaw n hn t :=
    funext fun x => rankThreeLieDerivative_rotation_integral hn t K hW x
  rw [he]
  exact rankThreeLieDerivative_rotation_integral hn t K hU x

theorem rankThreeLieDerivative_heat_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => rankThreeLieDerivative K
      (rankThreeRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  let W : Amb n → End n → RankThree n := fun x A => rankThreePullback A (V (A x))
  let U : Amb n → End n → RankThree n := fun x A => rankThreeLieDerivative K (fun y => W y A) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rankThreePullback_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := rankThreeLieDerivative_smooth_family K hW
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U) (f := I) hU.continuous hI
  have he (p : ℝ × Amb n) : rankThreeLieDerivative K (rankThreeRotationHeat hn (Real.toNNReal p.1) V) p.2 =
      ∫ g : TensorRotationGroup n, U p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    rankThreeLieDerivative_rotation_integral hn (Real.toNNReal p.1) K hW p.2
  simp_rw [he]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem rankThreeLieDerivative_second_heat_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => rankThreeLieDerivative K (rankThreeLieDerivative K
      (rankThreeRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let W : Amb n → End n → RankThree n := fun x A => rankThreePullback A (V (A x))
  let U : Amb n → End n → RankThree n := fun x A => rankThreeLieDerivative K (fun y => W y A) x
  let U' : Amb n → End n → RankThree n := fun x A => rankThreeLieDerivative K (fun y => U y A) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := rankThreePullback_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := rankThreeLieDerivative_smooth_family K hW
  have hU' : ContDiff ℝ ∞ (Function.uncurry U') := rankThreeLieDerivative_smooth_family K hU
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U' p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U') (f := I) hU'.continuous hI
  have he (p : ℝ × Amb n) : rankThreeLieDerivative K (rankThreeLieDerivative K
      (rankThreeRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, U' p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    rankThreeLieDerivative_second_rotation_integral hn (Real.toNNReal p.1) K hW p.2
  simp_rw [he]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem rankThreeCasimir_heat_joint_continuous (hn : 0 < n)
    {V : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => rankThreeCasimir
      (rankThreeRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  unfold rankThreeCasimir
  dsimp only
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    rankThreeLieDerivative_second_heat_joint_continuous hn _ hV).const_smul (1/(2*(n : ℝ)))

end YauGap.Geometry
