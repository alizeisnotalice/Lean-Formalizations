module
public import R564R566.ConvergenceIntervalWeight
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal
namespace PTZ.R564R566

universe convU

abbrev EffectiveTuple (i:ℕ) := ∀ j:Fin (i+2),MasterSample (convergenceTable j.val)
abbrev EffectivePrefix (i:ℕ) := ∀ j:Fin (i+1),MasterSample (convergenceTable j.val)
abbrev EarlierBlank (i:ℕ) := ∀ j:Fin i,Fin (stageJmax.{convU} j.val)
abbrev OffsetSample (i:ℕ) := EffectiveTuple i×EarlierBlank.{convU} i
abbrev RecentBlank (i:ℕ) := Fin (extractionK (i+3) (convergenceM.{convU} i))

def previousLabel (i:ℕ) (a:EffectivePrefix i) : UnitAddCircle :=
  ∑ j:Fin (i+1),ZMod.toAddCircle (masterLabel (convergenceTable j.val) (a j))

def terminalDigit (i:ℕ) (a:EffectivePrefix i) : ZMod (convergenceTable (i+1)).p :=
  phaseDigit (convergenceTable (i+1)).primeLarge (previousLabel i a) (alternatingPhase (i+1))

def previousWeight (i:ℕ) (u:ℝ) (a:EffectivePrefix i) : ℝ :=
  ∏ j:Fin (i+1),masterWeight (convergenceTable j.val) u (a j)

def terminalWeight (i:ℕ) (condition:Bool) (u:ℝ) (pre:EffectivePrefix i)
    (a:MasterSample (convergenceTable (i+1))) : ℝ :=
  if condition then masterConditionWeight (convergenceTable (i+1)) u (terminalDigit i pre) a
  else masterWeight (convergenceTable (i+1)) u a

def effectiveWeight (i:ℕ) (condition:Bool) (u:ℝ) (a:EffectiveTuple i) : ℝ :=
  previousWeight i u (Fin.init a)*terminalWeight i condition u (Fin.init a) (a (Fin.last (i+1)))

def earlierBlankWeight (i:ℕ) (u:ℝ) (a:EarlierBlank.{convU} i) : ℝ :=
  ∏ j:Fin i,initialWeight (stageJ (convergenceM.{convU} j.val) (j.val+3) u) (a j)

def recentBlankWeight (i:ℕ) (u:ℝ) (s:RecentBlank.{convU} i) : ℝ :=
  initialWeight (stageJ (convergenceM.{convU} i) (i+3) u) s

def offsetWeight (i:ℕ) (condition:Bool) (u:ℝ) (a:OffsetSample.{convU} i) : ℝ :=
  effectiveWeight i condition u a.1*earlierBlankWeight i u a.2

def jointOffsetWeight (i:ℕ) (condition:Bool) (u:ℝ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) : ℝ :=
  offsetWeight i condition u a.1*recentBlankWeight i u a.2

def mixedOffsetWeight (i:ℕ) (condition:Bool) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) : ℝ :=
  ∫u,jointOffsetWeight i condition u a ∂parameterMeasure

theorem previousWeight_nonneg (i:ℕ) (u:ℝ) (a:EffectivePrefix i) :
    0 ≤ previousWeight i u a := prod_nonneg (fun _ _=>masterWeight_nonneg _ _ _)

theorem terminalWeight_nonneg (i:ℕ) (condition:Bool) (u:ℝ) (pre:EffectivePrefix i)
    (a:MasterSample (convergenceTable (i+1))) : 0 ≤ terminalWeight i condition u pre a := by
  cases condition <;> simp [terminalWeight,masterConditionWeight_nonneg,masterWeight_nonneg]

theorem effectiveWeight_nonneg (i:ℕ) (condition:Bool) (u:ℝ) (a:EffectiveTuple i) :
    0 ≤ effectiveWeight i condition u a := mul_nonneg (previousWeight_nonneg _ _ _) (terminalWeight_nonneg _ _ _ _ _)

theorem earlierBlankWeight_nonneg (i:ℕ) (u:ℝ) (a:EarlierBlank.{convU} i) :
    0 ≤ earlierBlankWeight i u a := prod_nonneg (fun _ _=>initialWeight_nonneg _)

theorem recentBlankWeight_nonneg (i:ℕ) (u:ℝ) (s:RecentBlank.{convU} i) :
    0 ≤ recentBlankWeight i u s := initialWeight_nonneg _

theorem offsetWeight_nonneg (i:ℕ) (condition:Bool) (u:ℝ) (a:OffsetSample.{convU} i) :
    0 ≤ offsetWeight i condition u a := mul_nonneg (effectiveWeight_nonneg _ _ _ _) (earlierBlankWeight_nonneg _ _ _)

theorem jointOffsetWeight_nonneg (i:ℕ) (condition:Bool) (u:ℝ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    0 ≤ jointOffsetWeight i condition u a := mul_nonneg (offsetWeight_nonneg _ _ _ _) (recentBlankWeight_nonneg _ _ _)

theorem previousWeight_sum (i:ℕ) (u:ℝ) : ∑a:EffectivePrefix i,previousWeight i u a=1 :=
  pi_weight_mass _ (fun _=>masterWeight_sum _ _)

theorem terminalWeight_sum (i:ℕ) (condition:Bool) (u:ℝ) (pre:EffectivePrefix i) :
    ∑a,terminalWeight i condition u pre a=1 := by
  cases condition <;> simp only [terminalWeight,Bool.false_eq_true,if_false,if_true,
    masterWeight_sum,masterConditionWeight_sum]

theorem effectiveWeight_sum (i:ℕ) (condition:Bool) (u:ℝ) : ∑a:EffectiveTuple i,effectiveWeight i condition u a=1 := by
  classical
  let E := Fin.snocEquiv (fun j:Fin (i+2)=>MasterSample (convergenceTable j.val))
  rw [←Fintype.sum_equiv E (fun a=>effectiveWeight i condition u (E a)) _ (fun _=>rfl)]
  simp only [E,Fin.snocEquiv_apply,effectiveWeight,Fin.init_snoc,Fin.snoc_last]
  rw [Fintype.sum_prod_type_right]
  simp_rw [←mul_sum]
  simp [terminalWeight_sum,previousWeight_sum]

theorem earlierBlankWeight_sum (i:ℕ) (u:ℝ) : ∑a:EarlierBlank.{convU} i,earlierBlankWeight i u a=1 :=
  pi_weight_mass _ (fun j=>initialWeight_sum
    ((convergenceM_pos.{convU} j.val).trans_le (stageJ_ge_M.{convU} j.val u)) (stageJ_le_max.{convU} j.val u))

theorem recentBlankWeight_sum (i:ℕ) (u:ℝ) : ∑s:RecentBlank.{convU} i,recentBlankWeight i u s=1 :=
  initialWeight_sum ((convergenceM_pos.{convU} i).trans_le (stageJ_ge_M.{convU} i u))
    ((stageJ_le_max.{convU} i u).trans (stageJmax_le_K.{convU} i))

theorem offsetWeight_sum (i:ℕ) (condition:Bool) (u:ℝ) : ∑a:OffsetSample.{convU} i,offsetWeight i condition u a=1 := by
  unfold offsetWeight
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,earlierBlankWeight_sum,mul_one]
  exact effectiveWeight_sum i condition u

theorem jointOffsetWeight_sum (i:ℕ) (condition:Bool) (u:ℝ) :
    ∑a:OffsetSample.{convU} i×RecentBlank.{convU} i,jointOffsetWeight i condition u a=1 := by
  unfold jointOffsetWeight
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum,recentBlankWeight_sum,mul_one]
  exact offsetWeight_sum i condition u

theorem jointOffsetWeight_le_one (i:ℕ) (condition:Bool) (u:ℝ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    jointOffsetWeight i condition u a ≤ 1 :=
  (single_le_sum (s:=univ) (f:=jointOffsetWeight i condition u) (fun x hx=>jointOffsetWeight_nonneg i condition u x) (mem_univ a)).trans_eq (jointOffsetWeight_sum i condition u)

theorem previousWeight_measurable (i:ℕ) (a:EffectivePrefix i) : Measurable (fun u:ℝ=>previousWeight i u a) :=
  Finset.measurable_prod _ (fun j _=>masterWeight_measurable _ _)

theorem terminalWeight_measurable (i:ℕ) (condition:Bool) (pre:EffectivePrefix i)
    (a:MasterSample (convergenceTable (i+1))) : Measurable (fun u:ℝ=>terminalWeight i condition u pre a) := by
  cases condition
  · exact masterWeight_measurable _ _
  · exact masterConditionWeight_measurable _ _ _

theorem effectiveWeight_measurable (i:ℕ) (condition:Bool) (a:EffectiveTuple i) :
    Measurable (fun u:ℝ=>effectiveWeight i condition u a) :=
  (previousWeight_measurable i _).mul (terminalWeight_measurable i condition _ _)

theorem earlierBlankWeight_measurable (i:ℕ) (a:EarlierBlank.{convU} i) :
    Measurable (fun u:ℝ=>earlierBlankWeight i u a) :=
  Finset.measurable_prod _ (fun j _=>initialWeight_stage_measurable j.val _ _)

theorem recentBlankWeight_measurable (i:ℕ) (s:RecentBlank.{convU} i) :
    Measurable (fun u:ℝ=>recentBlankWeight i u s) := initialWeight_stage_measurable i _ s

theorem jointOffsetWeight_measurable (i:ℕ) (condition:Bool) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    Measurable (fun u:ℝ=>jointOffsetWeight i condition u a) :=
  ((effectiveWeight_measurable i condition _).mul (earlierBlankWeight_measurable i _)).mul (recentBlankWeight_measurable i _)

theorem jointOffsetWeight_integrable (i:ℕ) (condition:Bool) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    Integrable (fun u:ℝ=>jointOffsetWeight i condition u a) parameterMeasure :=
  Integrable.of_bound (jointOffsetWeight_measurable i condition a).aestronglyMeasurable 1
    (ae_of_all _ (fun u=>by rw [Real.norm_of_nonneg (jointOffsetWeight_nonneg _ _ _ _)];exact jointOffsetWeight_le_one _ _ _ _))

theorem mixedOffsetWeight_nonneg (i:ℕ) (condition:Bool) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    0 ≤ mixedOffsetWeight i condition a := integral_nonneg (fun u=>jointOffsetWeight_nonneg _ _ _ _)

theorem mixedOffsetWeight_sum (i:ℕ) (condition:Bool) : ∑a,mixedOffsetWeight.{convU} i condition a=1 := by
  unfold mixedOffsetWeight
  rw [←integral_finsetSum _ (fun a _=>jointOffsetWeight_integrable i condition a)]
  simp_rw [jointOffsetWeight_sum]
  simp [Measure.real,measure_univ]

theorem mixedOffsetWeight_cap (i:ℕ) (condition:Bool) (s:RecentBlank.{convU} i) :
    ∑y:OffsetSample.{convU} i,mixedOffsetWeight i condition (y,s) ≤ 1/(convergenceM.{convU} i:ℝ) := by
  unfold mixedOffsetWeight
  rw [←integral_finsetSum _ (fun a _=>jointOffsetWeight_integrable i condition (a,s))]
  have he (u:ℝ) : (∑y:OffsetSample.{convU} i,jointOffsetWeight i condition u (y,s))=recentBlankWeight i u s := by
    change (∑ y:OffsetSample.{convU} i,offsetWeight i condition u y*recentBlankWeight i u s)=_
    rw [←sum_mul,offsetWeight_sum,one_mul]
  simp_rw [he]
  have hB (u:ℝ) : recentBlankWeight i u s ≤ 1/(convergenceM.{convU} i:ℝ) :=
    initialWeight_le (convergenceM_pos.{convU} i) (stageJ_ge_M.{convU} i u) s
  have hI : Integrable (fun u:ℝ=>recentBlankWeight i u s) parameterMeasure := by
    apply Integrable.of_bound (recentBlankWeight_measurable i s).aestronglyMeasurable (1/(convergenceM.{convU} i:ℝ))
    exact ae_of_all _ (fun u=>by rw [Real.norm_of_nonneg (recentBlankWeight_nonneg _ _ _)];exact hB u)
  have hh := integral_mono hI (integrable_const (1/(convergenceM.{convU} i:ℝ))) hB
  simpa [Measure.real,measure_univ] using hh

theorem offsetSample_card (i:ℕ) :
    Fintype.card (OffsetSample.{convU} i)=offsetCardBound i (fun j:Fin i=>convergenceM.{convU} j.val) := by
  unfold OffsetSample EffectiveTuple EarlierBlank offsetCardBound
  rw [Fintype.card_prod,Fintype.card_pi,Fintype.card_pi]
  congr 1
  apply prod_congr rfl
  intro j hj
  exact Fintype.card_fin _

end PTZ.R564R566
