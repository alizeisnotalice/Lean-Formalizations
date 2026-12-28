module
public import R564R566.ConvergencePath
public import R564R566.ConvergenceFiniteLaw
public import R564R566.ConvergenceSamples
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators
namespace PTZ.R564R566

universe convU

abbrev MultiplierSample (i:ℕ) := Fin (convergenceTable i).r→Fin (convH (convergenceTable i) 1)
abbrev MultiplierPrefix (i:ℕ) := ∀j:Fin (i+2),MultiplierSample j.val
abbrev DirectionPrefix (i:ℕ) := ∀j:Fin (i+2),convRows (convergenceTable j.val)

def prefixRows (i:ℕ) (p:DirectionPath) : DirectionPrefix i := fun j=>p j.val

def combineEffective (i:ℕ) (t:MultiplierPrefix i) (e:DirectionPrefix i) : EffectiveTuple i :=
  fun j=>(t j,e j)

def pathMultiplierWeight (i:ℕ) (u:ℝ) (a:MultiplierPrefix i) : ℝ :=
  ∏j:Fin (i+2),multiplierWeight (convergenceTable j.val) u (a j)

def pathSampleWeight (i:ℕ) (u:ℝ) (a:(MultiplierPrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i) : ℝ :=
  pathMultiplierWeight i u a.1.1*earlierBlankWeight.{convU} i u a.1.2*recentBlankWeight.{convU} i u a.2

def pathSampleTime (P:ℕ→ℕ) (i:ℕ) (q:ℤ) (e:DirectionPrefix i)
    (a:(MultiplierPrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i) : ℤ :=
  sampledTime.{convU} P i q ((combineEffective i a.1.1 e,a.1.2),a.2)

theorem pathGamma_push (P:ℕ→ℕ) (p:DirectionPath) (u:ℝ) (i:ℕ) :
    boxGamma (pathBoxes.{convU} P p) u i=
      pushLaw (multiplierWeight (convergenceTable i) u)
        (fun t=>effectiveCode P i (masterEffective (convergenceTable i) (t,p i))) := by
  unfold boxGamma
  change (∏j∈range (convergenceTable i).r,
    scaledLaw (convergencePathCoeff P p i j) (uniformIntLaw (convH (convergenceTable i) u)))=_
  rw [←Fin.prod_univ_eq_prod_range (fun j=>scaledLaw (convergencePathCoeff P p i j) (uniformIntLaw (convH (convergenceTable i) u)))]
  simp_rw [scaledUniform_push (convH_le_max (convergenceTable i) u)]
  rw [pushLaw_prod]
  unfold pushLaw multiplierWeight
  apply sum_congr rfl
  intro t ht
  change AddMonoidAlgebra.single _ _=AddMonoidAlgebra.single (effectiveCode P i (masterEffective (convergenceTable i) (t,p i))) _
  rw [effectiveCode_path]

theorem pathBlank_push (P:ℕ→ℕ) (p:DirectionPath) (u:ℝ) (i K:ℕ)
    (hK:stageJ (convergenceM.{convU} i) (i+3) u ≤ K) :
    scaledLaw ((pathBoxes.{convU} P p).orderCoeff i) (uniformIntLaw ((pathBoxes.{convU} P p).J u i))=
      pushLaw (fun s:Fin K=>initialWeight (stageJ (convergenceM.{convU} i) (i+3) u) s)
        (fun s=>(orderPosition P i:ℤ)*(s.val+1:ℕ)) :=
  scaledUniform_push hK _

theorem pathSigma_push (P:ℕ→ℕ) (p:DirectionPath) (u:ℝ) (i:ℕ) (q:ℤ) :
    (pathParameterLaw.{convU} P p).sigma u 0 (i+1) ((orderPosition P (i+1):ℤ)*q)=
      pushLaw (pathSampleWeight.{convU} i u) (pathSampleTime.{convU} P i q (prefixRows i p)) := by
  unfold IntegerParameterLaw.sigma finiteSigma
  have hRange : Ico 0 (i+1)=range (i+1) := by ext j;simp
  rw [hRange]
  change (∏j∈range (i+1),boxRho (pathBoxes.{convU} P p) u j)*
    boxGamma (pathBoxes.{convU} P p) u (i+1)*intDirac ((orderPosition P (i+1):ℤ)*q)=_
  unfold boxRho
  rw [prod_mul_distrib]
  rw [show (∏j∈range (i+1),boxGamma (pathBoxes.{convU} P p) u j)*
      (∏j∈range (i+1),scaledLaw ((pathBoxes.{convU} P p).orderCoeff j) (uniformIntLaw ((pathBoxes.{convU} P p).J u j)))*
      boxGamma (pathBoxes.{convU} P p) u (i+1) =
      (∏j∈range (i+2),boxGamma (pathBoxes.{convU} P p) u j)*
      (∏j∈range i,scaledLaw ((pathBoxes.{convU} P p).orderCoeff j) (uniformIntLaw ((pathBoxes.{convU} P p).J u j)))*
      scaledLaw ((pathBoxes.{convU} P p).orderCoeff i) (uniformIntLaw ((pathBoxes.{convU} P p).J u i)) by
    have hG := prod_range_succ (fun j=>boxGamma (pathBoxes.{convU} P p) u j) (i+1)
    have hB := prod_range_succ (fun j=>scaledLaw ((pathBoxes.{convU} P p).orderCoeff j) (uniformIntLaw ((pathBoxes.{convU} P p).J u j))) i
    rw [hG,hB]
    ring]
  rw [←Fin.prod_univ_eq_prod_range (fun j=>boxGamma (pathBoxes.{convU} P p) u j),
    ←Fin.prod_univ_eq_prod_range (fun j=>scaledLaw ((pathBoxes.{convU} P p).orderCoeff j) (uniformIntLaw ((pathBoxes.{convU} P p).J u j)))]
  simp_rw [pathGamma_push]
  have hOld (j:Fin i) := pathBlank_push P p u j.val (stageJmax.{convU} j.val) (stageJ_le_max.{convU} j.val u)
  have hRecent := pathBlank_push P p u i (extractionK (i+3) (convergenceM.{convU} i))
    ((stageJ_le_max.{convU} i u).trans (stageJmax_le_K.{convU} i))
  simp_rw [hOld,hRecent,pushLaw_prod,pushLaw_prodPair,pushLaw_addConst]
  unfold pushLaw pathSampleWeight pathSampleTime pathMultiplierWeight earlierBlankWeight recentBlankWeight
    sampledTime offsetValue combineEffective prefixRows
  apply sum_congr rfl
  intro a ha
  congr 1 <;> ring

theorem pathSigma_expect {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P:ℕ→ℕ) (p:DirectionPath) (u:ℝ) (i:ℕ) (q:ℤ) (F:ℤ→E) :
    intAverage ((pathParameterLaw.{convU} P p).sigma u 0 (i+1) ((orderPosition P (i+1):ℤ)*q)) F=
      ∑a,pathSampleWeight.{convU} i u a • F (pathSampleTime.{convU} P i q (prefixRows i p) a) := by
  rw [pathSigma_push,pushLaw_expect]

end PTZ.R564R566
