module
public import R564R566.ConvergenceLp
@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
open scoped BigOperators ENNReal Topology Classical
namespace PTZ.R564R566

universe convU

abbrev OuterSample (i:ℕ) := (EffectivePrefix i×EarlierBlank.{convU} i)×RecentBlank.{convU} i

def outerWeight (i:ℕ) (u:ℝ) (o:OuterSample.{convU} i) : ℝ :=
  previousWeight i u o.1.1*earlierBlankWeight i u o.1.2*recentBlankWeight i u o.2

theorem outerWeight_nonneg (i:ℕ) (u:ℝ) (o:OuterSample.{convU} i) : 0 ≤ outerWeight i u o :=
  mul_nonneg (mul_nonneg (previousWeight_nonneg _ _ _) (earlierBlankWeight_nonneg _ _ _)) (recentBlankWeight_nonneg _ _ _)

theorem outerWeight_sum (i:ℕ) (u:ℝ) : ∑o:OuterSample.{convU} i,outerWeight i u o=1 := by
  unfold outerWeight
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp_rw [←mul_sum,recentBlankWeight_sum,mul_one,←mul_sum,earlierBlankWeight_sum,mul_one]
  exact previousWeight_sum _ _

def terminalCombineEquiv (i:ℕ) :
    OuterSample.{convU} i×MasterSample (convergenceTable (i+1)) ≃ OffsetSample.{convU} i×RecentBlank.{convU} i where
  toFun z:=((Fin.snoc z.1.1.1 z.2,z.1.1.2),z.1.2)
  invFun y:=(((Fin.init y.1.1,y.1.2),y.2),y.1.1 (Fin.last (i+1)))
  left_inv z:=by rcases z with ⟨⟨⟨p,b⟩,s⟩,v⟩;simp [Fin.init_snoc,Fin.snoc_last]
  right_inv y:=by rcases y with ⟨⟨p,b⟩,s⟩;simp

def outerTime (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (o:OuterSample.{convU} i) : ℤ :=
  (orderPosition P (i+1):ℤ)*t+
    (∑j:Fin (i+1),effectiveCode P j.val (masterEffective (convergenceTable j.val) (o.1.1 j)))+
      (∑j:Fin i,(orderPosition P j.val:ℤ)*((o.1.2 j).val+1:ℕ))+
      (orderPosition P i:ℤ)*(o.2.val+1:ℕ)

theorem terminalCombine_time (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (o:OuterSample.{convU} i) (v:MasterSample (convergenceTable (i+1))) :
    sampledTime P i t (terminalCombineEquiv.{convU} i (o,v))=
      outerTime P i t o+effectiveCode P (i+1) (masterEffective (convergenceTable (i+1)) v) := by
  unfold sampledTime offsetValue terminalCombineEquiv outerTime
  simp only [Equiv.coe_fn_mk]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc,Fin.snoc_last]
  ring

theorem terminalCombine_weight (i:ℕ) (condition:Bool) (u:ℝ) (o:OuterSample.{convU} i)
    (v:MasterSample (convergenceTable (i+1))) :
    jointOffsetWeight i condition u (terminalCombineEquiv.{convU} i (o,v))=
      outerWeight i u o*terminalWeight i condition u o.1.1 v := by
  unfold jointOffsetWeight offsetWeight effectiveWeight outerWeight terminalCombineEquiv
  simp only [Equiv.coe_fn_mk,Fin.init_snoc,Fin.snoc_last]
  ring

variable {Ω:Type convU} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (V:ProbabilityAction ℤ Ω μ) {k:ℕ} (f:Fin k → Ω → ComplexDisk) (hf:∀j,Measurable (f j))
variable (a:Fin k → ℤ)

def terminalAverageLp (P:ℕ → ℕ) (i:ℕ) (condition:Bool) (u:ℝ) (c:ℤ) (pre:EffectivePrefix i) : ParameterL2 μ :=
  weightedPowerVector μ V f hf a (terminalWeight i condition u pre)
    (fun v=>c+effectiveCode P (i+1) (masterEffective (convergenceTable (i+1)) v))

theorem stageAverageAt_split (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (condition:Bool) (u:ℝ) :
    stageAverageAt μ V f hf a P i t condition u=
      ∑o:OuterSample.{convU} i,outerWeight i u o • terminalAverageLp μ V f hf a P i condition u (outerTime P i t o) o.1.1 := by
  unfold stageAverageAt weightedPowerVector
  rw [←Fintype.sum_equiv (terminalCombineEquiv.{convU} i) _ _ (fun _=>rfl),Fintype.sum_prod_type]
  simp_rw [terminalCombine_weight,terminalCombine_time]
  unfold terminalAverageLp weightedPowerVector
  simp_rw [smul_sum,smul_smul]

theorem terminalAverageLp_condition (P:ℕ → ℕ) (i:ℕ) (u:ℝ) (c:ℤ) (pre:EffectivePrefix i) (d:ℤ)
    (ha:∀j:Option (Fin k),d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ)) :
    ‖terminalAverageLp μ V f hf a P i true u c pre-terminalAverageLp μ V f hf a P i false u c pre‖ ≤
      (1/2:ℝ)^(i+3) := by
  let T:=convergenceTable (i+1)
  let g:=fun j x=>(f j x:ℂ)
  let b:=terminalDigit i pre
  let φ:=effectiveCode P (i+1)
  let time:=fun v:MasterSample T=>c+φ (masterEffective T v)
  let U:=terminalAverageLp μ V f hf a P i true u c pre
  let W:=terminalAverageLp μ V f hf a P i false u c pre
  have hU : U=ᵐ[μ] fun x=>conditionedExpectC (convJointPMF T u) (convJointLabel T u) b
      (fun v=>powerPoint V a g (c+φ (convJointEffective T u v)) x) := by
    filter_upwards [weightedPowerVector_coe μ V f hf a (terminalWeight i true u pre) time] with x hx
    change U x=weightedPowerAverage _ time V a g x at hx
    rw [hx]
    unfold weightedPowerAverage
    change (∑v,(masterConditionWeight T u b v:ℂ)*powerPoint V a g (c+φ (masterEffective T v)) x)=_
    rw [masterCondition_expect]
    congr 1
  have hW : W=ᵐ[μ] fun x=>pmfExpectC (convJointPMF T u)
      (fun v=>powerPoint V a g (c+φ (convJointEffective T u v)) x) := by
    filter_upwards [weightedPowerVector_coe μ V f hf a (terminalWeight i false u pre) time] with x hx
    change W x=weightedPowerAverage _ time V a g x at hx
    rw [hx]
    unfold weightedPowerAverage
    change (∑v,(masterWeight T u v:ℂ)*powerPoint V a g (c+φ (masterEffective T v)) x)=_
    rw [masterExpectC_actual]
    congr 1
  have he : (∫x,‖(U-W) x‖^2 ∂μ)=∫x,‖conditionDiff (convJointPMF T u) (convJointLabel T u) b
       (fun v=>powerPoint V a g (c+φ (convJointEffective T u v))) x‖^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub U W,hU,hW] with x hx h1 h2
    rw [hx]
    change ‖U x-W x‖^2=_
    rw [h1,h2]
    rfl
  have hN : ‖U-W‖=Real.sqrt (∫x,‖(U-W) x‖^2 ∂μ) := by rw [←parameterL2_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  change ‖U-W‖ ≤ _
  rw [hN,he]
  exact convTable_conditioning T u μ V a d ha g (fun j=>measurable_subtypeVal.comp (hf j))
    (fun j x=>disk_norm_le _) φ c b

theorem stageAverageAt_condition (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (u:ℝ) (d:ℤ)
    (ha:∀j:Option (Fin k),d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ)) :
    ‖stageAverageAt μ V f hf a P i t true u-stageAverageAt μ V f hf a P i t false u‖ ≤ (1/2:ℝ)^(i+3) := by
  rw [stageAverageAt_split,stageAverageAt_split,←sum_sub_distrib]
  simp_rw [←smul_sub]
  refine (norm_sum_le _ _).trans ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (outerWeight_nonneg _ _ _)]
  refine (sum_le_sum (fun o _=>mul_le_mul_of_nonneg_left
    (terminalAverageLp_condition μ V f hf a P i u (outerTime P i t o) o.1.1 d ha) (outerWeight_nonneg i u o))).trans_eq ?_
  rw [←sum_mul,outerWeight_sum,one_mul]

theorem stageAverage_condition (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (d:ℤ)
    (ha:∀j:Option (Fin k),d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ)) :
    ‖stageAverage μ V f hf a P i t true-stageAverage μ V f hf a P i t false‖ ≤ (1/2:ℝ)^(i+3) := by
  rw [stageAverage_eq_integral,stageAverage_eq_integral]
  have hI (b:Bool) : Integrable (stageAverageAt μ V f hf a P i t b) parameterMeasure :=
    Integrable.of_bound (stageAverageAt_measurable μ V f hf a P i t b).aestronglyMeasurable 1
      (ae_of_all _ (stageAverageAt_norm μ V f hf a P i t b))
  rw [←integral_sub (hI true) (hI false)]
  have h := norm_integral_le_of_norm_le_const (μ:=parameterMeasure)
    (ae_of_all _ (fun u=>stageAverageAt_condition μ V f hf a P i t u d ha))
  simpa [Measure.real,measure_univ] using h

def selectedAverageLp (P:ℕ → ℕ) (i:ℕ) (t:ℤ) : ParameterL2 μ :=
  weightedPowerVector μ V f hf a (uniformSetWeight (selectedStage.{convU} P i).B) (sampledTime P i t)

theorem selectedAverage_error (P:ℕ → ℕ) (i:ℕ) (t:ℤ) (d:ℤ)
    (ha:∀j:Option (Fin k),d ≤ withZeroPosition a j ∧ withZeroPosition a j ≤ d+(i+3:ℕ)) :
    ‖selectedAverageLp μ V f hf a P i t-stageAverage μ V f hf a P i t false‖ ≤
      (1/2:ℝ)^(i+1)+(1/2:ℝ)^(i+3) := by
  have h := (selectedStage.{convU} P i).uniformL2 μ V t a d ha (fun j x=>(f j x:ℂ))
    (fun j=>measurable_subtypeVal.comp (hf j)) (fun j x=>disk_norm_le _)
  have h1 : ‖selectedAverageLp μ V f hf a P i t-stageAverage μ V f hf a P i t true‖ ≤ (1/2:ℝ)^(i+1) := by
    unfold selectedAverageLp stageAverage
    rw [weightedPowerVector_norm_diff]
    exact h
  have he : selectedAverageLp μ V f hf a P i t-stageAverage μ V f hf a P i t false =
      (selectedAverageLp μ V f hf a P i t-stageAverage μ V f hf a P i t true)+
      (stageAverage μ V f hf a P i t true-stageAverage μ V f hf a P i t false) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h1 (stageAverage_condition μ V f hf a P i t d ha))

end PTZ.R564R566
