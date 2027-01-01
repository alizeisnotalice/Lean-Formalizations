module

public import Gap.Selection.RankThreeWeightedGreen
public import Gap.Selection.RankThreeCasimirJets
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem rankThreeLieDerivative_time_derivative {U : ℝ → Amb n → RankThree n} {P : Amb n → RankThree n}
    {r : ℝ} {x : Amb n} (K : End n)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => rankThreeLieDerivative K (U s) x) (rankThreeLieDerivative K P x) r := by
  let A : (Amb n →L[ℝ] RankThree n) →L[ℝ] RankThree n :=
    ContinuousLinearMap.apply ℝ (RankThree n) (K x)
  have hA : HasDerivAt (fun s => A (fderiv ℝ (U s) x)) (A (fderiv ℝ P x)) r := by
    have hAt : HasFDerivAt (⇑A) A (fderiv ℝ (U r) x) :=
      ContinuousLinearMap.hasFDerivAt A (x := fderiv ℝ (U r) x)
    exact hAt.comp_hasDerivAt r (f := fun s => fderiv ℝ (U s) x) hD
  have hS := (rankThreeSlotCLM K).hasFDerivAt.comp_hasDerivAt r hU
  exact hA.fun_add hS

theorem rankThreeJet_time_derivative {U : ℝ → Amb n → RankThree n} {P : Amb n → RankThree n}
    {r : ℝ} {x : Amb n}
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => rankThreeJet (U s) x) (rankThreeJet P x) r := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => RankThree n)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  have h (p : RotationPlanes n) :
      HasDerivAt (fun s => c • rankThreeLieDerivative (coordinateKilling p) (U s) x)
        (c • rankThreeLieDerivative (coordinateKilling p) P x) r :=
    (rankThreeLieDerivative_time_derivative _ hU hD).const_smul c
  have he := hasDerivAt_pi.mpr h
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r he

theorem rankThreeJet_joint_continuous {U : ℝ → Amb n → RankThree n}
    (hU : Continuous (Function.uncurry U))
    (hD : Continuous (fun p : ℝ × Amb n => fderiv ℝ (U p.1) p.2)) :
    Continuous (fun p : ℝ × Amb n => rankThreeJet (U p.1) p.2) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => RankThree n)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  apply E.continuous.comp
  apply continuous_pi
  intro p
  let K := coordinateKilling p
  have hA := hD.clm_apply (K.continuous.comp continuous_snd)
  have hS := (rankThreeSlotCLM K).continuous.comp hU
  exact (hA.add hS).const_smul c

theorem rankThreeJet_neg {V : Amb n → RankThree n} (x : Amb n) :
    rankThreeJet (fun y => -V y) x = -rankThreeJet V x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  change c • rankThreeLieDerivative K (fun y => -V y) x = -(c • rankThreeLieDerivative K V x)
  have he : rankThreeLieDerivative K (fun y => -V y) x = -(rankThreeLieDerivative K V x) := by
    let J := rankThreeSlotCLM K
    change fderiv ℝ (fun y => -V y) x (K x)+J (-V x) = -(fderiv ℝ V x (K x)+J (V x))
    have hN : fderiv ℝ (fun y => -V y) x = -fderiv ℝ V x := fderiv_neg (f := V) (x := x)
    rw [hN,map_neg]
    change -fderiv ℝ V x (K x)+ -J (V x) = _
    abel
  rw [he,smul_neg]

end YauGap.Selection
