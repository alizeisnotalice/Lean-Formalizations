module

public import Gap.Paper.FixedRankWeightedGreen
public import Gap.Paper.FixedRankCasimirJets
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry

variable {n k : ℕ}
set_option maxHeartbeats 2200000

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem fixedRankLieDerivative_time_derivative {U : ℝ → Amb n → FixedRank n k} {P : Amb n → FixedRank n k}
    {r : ℝ} {x : Amb n} (K : End n)
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))(hP:ContDiff ℝ ∞ P)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => fixedRankLieDerivative K (U s) x) (fixedRankLieDerivative K P x) r := by
  let A : (Amb n →L[ℝ] FixedRank n k) →L[ℝ] FixedRank n k :=
    ContinuousLinearMap.apply ℝ (FixedRank n k) (K x)
  have hA : HasDerivAt (fun s => A (fderiv ℝ (U s) x)) (A (fderiv ℝ P x)) r := by
    have hAt : HasFDerivAt (⇑A) A (fderiv ℝ (U r) x) :=
      ContinuousLinearMap.hasFDerivAt A (x := fderiv ℝ (U r) x)
    exact hAt.comp_hasDerivAt r (f := fun s => fderiv ℝ (U s) x) hD
  have hS := (fixedRankSlotCLM K).hasFDerivAt.comp_hasDerivAt r hU
  simp_rw [fixedRankLieDerivative_decompose K (hSmooth _) x,fixedRankLieDerivative_decompose K hP x]
  exact hA.fun_add hS

theorem fixedRankJet_time_derivative {U : ℝ → Amb n → FixedRank n k} {P : Amb n → FixedRank n k}
    {r : ℝ} {x : Amb n}
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))(hP:ContDiff ℝ ∞ P)
    (hU : HasDerivAt (fun s => U s x) (P x) r)
    (hD : HasDerivAt (fun s => fderiv ℝ (U s) x) (fderiv ℝ P x) r) :
    HasDerivAt (fun s => fixedRankJet (U s) x) (fixedRankJet P x) r := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  have h (p : RotationPlanes n) :
      HasDerivAt (fun s => c • fixedRankLieDerivative (coordinateKilling p) (U s) x)
        (c • fixedRankLieDerivative (coordinateKilling p) P x) r :=
    (fixedRankLieDerivative_time_derivative _ hSmooth hP hU hD).const_smul c
  have he := hasDerivAt_pi.mpr h
  exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r he

theorem fixedRankJet_joint_continuous {U : ℝ → Amb n → FixedRank n k}
    (hSmooth:∀s,ContDiff ℝ ∞ (U s))
    (hU : Continuous (Function.uncurry U))
    (hD : Continuous (fun p : ℝ × Amb n => fderiv ℝ (U p.1) p.2)) :
    Continuous (fun p : ℝ × Amb n => fixedRankJet (U p.1) p.2) := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : RotationPlanes n => FixedRank n k)).symm
  let c := Real.sqrt (1/(2*(n : ℝ)))
  apply E.continuous.comp
  apply continuous_pi
  intro p
  let K := coordinateKilling p
  have hA := hD.clm_apply (K.continuous.comp continuous_snd)
  have hS := (fixedRankSlotCLM K).continuous.comp hU
  have hEq:(fun p:ℝ×Amb n=>fixedRankLieDerivative K (U p.1) p.2)=
      fun p=>fderiv ℝ (U p.1) p.2 (K p.2)+(fixedRankSlotCLM K) (U p.1 p.2):=
    funext fun p=>fixedRankLieDerivative_decompose K (hSmooth p.1) p.2
  have hEq':(fun q:ℝ×Amb n=>c•fixedRankLieDerivative K (U q.1) q.2)=
      fun q=>c•(fderiv ℝ (U q.1) q.2 (K q.2)+(fixedRankSlotCLM K) (U q.1 q.2)):=
    funext fun q=>congrArg (fun z:FixedRank n k=>c•z) (fixedRankLieDerivative_decompose K (hSmooth q.1) q.2)
  change Continuous (fun q:ℝ×Amb n=>c•fixedRankLieDerivative K (U q.1) q.2)
  rw [hEq']
  exact (hA.add hS).const_smul c

theorem fixedRankJet_neg {V : Amb n → FixedRank n k} (hV:ContDiff ℝ ∞ V)(x : Amb n) :
    fixedRankJet (fun y => -V y) x = -fixedRankJet V x := by
  ext p : 1
  let c := Real.sqrt (1/(2*(n : ℝ)))
  let K := coordinateKilling p
  change c • fixedRankLieDerivative K (fun y => -V y) x = -(c • fixedRankLieDerivative K V x)
  have he : fixedRankLieDerivative K (fun y => -V y) x = -(fixedRankLieDerivative K V x) := by
    have hN':ContDiff ℝ ∞ (fun y=>-V y):=hV.neg
    rw [fixedRankLieDerivative_decompose K hN' x,fixedRankLieDerivative_decompose K hV x]
    let J := fixedRankSlotCLM (k:=k) K
    change fderiv ℝ (fun y => -V y) x (K x)+J (-V x) = -(fderiv ℝ V x (K x)+J (V x))
    have hN : fderiv ℝ (fun y => -V y) x = -fderiv ℝ V x := fderiv_neg (f := V) (x := x)
    rw [hN,map_neg]
    change -fderiv ℝ V x (K x)+ -J (V x) = _
    abel
  rw [he,smul_neg]

end YauGap.Selection
