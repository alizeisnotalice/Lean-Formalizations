module
public import R564R566.ConvergenceOffsetLaw
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace PTZ.R564R566

universe convU

instance {k:ℕ} (T:ConvergenceTable k) : Nonempty (MasterSample T) :=
  ⟨(fun _=>⟨0,convH_pos T 1⟩,fun _=>⟨physicalZero _,T.zero_mem⟩)⟩

instance (i:ℕ) : Nonempty (OffsetSample.{convU} i) :=
  ⟨(fun _=>Classical.choice inferInstance,fun j=>⟨0,stageJmax_pos.{convU} j.val⟩)⟩

def offsetValue (P:ℕ→ℕ) (i:ℕ) (a:OffsetSample.{convU} i) : ℤ :=
  (∑ j:Fin (i+2),effectiveCode P j.val (masterEffective (convergenceTable j.val) (a.1 j)))+
    ∑j:Fin i,(orderPosition P j.val:ℤ)*((a.2 j).val+1:ℕ)

def sampledTime (P:ℕ→ℕ) (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) : ℤ :=
  (orderPosition P (i+1):ℤ)*t+offsetValue P i a.1+(orderPosition P i:ℤ)*(a.2.val+1:ℕ)

theorem mixedOffsetWeight_support_column (i:ℕ) (condition:Bool) (a:OffsetSample.{convU} i×RecentBlank.{convU} i)
    (h: mixedOffsetWeight i condition a≠0) : a.2.val+1 ≤ stageJmax.{convU} i := by
  by_contra! hn
  apply h
  have he (u:ℝ) : jointOffsetWeight i condition u a=0 := by
    have hN : ¬a.2.val < stageJ (convergenceM.{convU} i) (i+3) u := by
      have hh:=stageJ_le_max.{convU} i u
      omega
    simp [jointOffsetWeight,recentBlankWeight,initialWeight,hN]
  simp [mixedOffsetWeight,he]

theorem mixedOffsetWeight_support_label (i:ℕ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i)
    (h:mixedOffsetWeight i true a≠0) :
    masterLabel (convergenceTable (i+1)) (a.1.1 (Fin.last (i+1)))=terminalDigit i (Fin.init a.1.1) := by
  by_contra hn
  apply h
  have he (u:ℝ) : jointOffsetWeight i true u a=0 := by
    unfold jointOffsetWeight offsetWeight effectiveWeight terminalWeight masterConditionWeight
    simp [hn]
  simp [mixedOffsetWeight,he]

def sampleOrder (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) (j:ℕ) : ℤ :=
  if h:j < i then ((a.1.2 ⟨j,h⟩).val+1:ℕ)
  else if j=i then (a.2.val+1:ℕ) else t

def sampleVector (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    ∀j,Fin (stageDim j)→ℤ :=
  fun j=>if h:j < i+2 then convDigit (convergenceTable j) (a.1.1 ⟨j,h⟩) (sampleOrder i t a j) else 0

theorem sampleVector_above (i j:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) (hj:i+2≤j) :
    sampleVector i t a j=0 := by simp [sampleVector,not_lt_of_ge hj]

theorem sampleVector_last (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i)
    {j:ℕ} (hj : j < i+2) :
    sampleVector i t a j (Fin.last (tensorBlockDim (convergenceTable j).r (2*(convergenceTable j).p-2)))=
      sampleOrder i t a j := by
  unfold sampleVector
  rw [dif_pos hj,convDigit_order]

theorem sampleVector_order_recent (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    sampleVector i t a i (Fin.last (tensorBlockDim (convergenceTable i).r (2*(convergenceTable i).p-2)))=(a.2.val+1:ℕ) := by
  rw [sampleVector_last _ _ _ (by omega),sampleOrder]
  simp

theorem sampleVector_order_terminal (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    sampleVector i t a (i+1) (Fin.last (tensorBlockDim (convergenceTable (i+1)).r (2*(convergenceTable (i+1)).p-2)))=t := by
  rw [sampleVector_last _ _ _ (by omega),sampleOrder]
  simp

theorem sampleVector_allowed (i t:ℕ) (ht:0 < t) (hT:t ≤ convergenceM.{convU} (i+1))
    (a:OffsetSample.{convU} i×RecentBlank.{convU} i) (ha:mixedOffsetWeight i true a≠0) :
    allowedBlockPrefix stageDim (stageDigits.{convU}) (i+2) (sampleVector i (t:ℤ) a) := by
  refine ⟨?_,fun j hj=>sampleVector_above _ _ _ _ hj⟩
  intro j
  by_cases h:j < i+2
  · unfold sampleVector sampleOrder
    rw [dif_pos h]
    by_cases hj : j < i
    · rw [dif_pos hj]
      apply stageDigits_mem
      · omega
      · have hh:=(a.1.2 ⟨j,hj⟩).isLt
        change (a.1.2 ⟨j,hj⟩).val < stageJmax.{convU} j at hh
        omega
    · rw [dif_neg hj]
      by_cases hk:j=i
      · rw [if_pos hk]
        have hh:=mixedOffsetWeight_support_column i true a ha
        apply stageDigits_mem
        · omega
        · simpa [hk] using hh
      · rw [if_neg hk]
        apply stageDigits_mem
        · exact ht
        · have he:j=i+1:=by omega
          rw [he]
          exact hT.trans (stageJ_ge_M.{convU} (i+1) 1)
  · rw [sampleVector_above _ _ _ _ (by omega)]
    exact stageDigits_zero _

theorem sampleVector_code (P:ℕ→ℕ) (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i) :
    blockPrefixCode stageDim P (i+2) (sampleVector i t a)=sampledTime P i t a := by
  unfold blockPrefixCode sampledTime offsetValue
  have he (j:Fin (i+2)) :
      blockLinearCode stageDim P j.val (sampleVector i t a j.val)=
        effectiveCode P j.val (masterEffective (convergenceTable j.val) (a.1.1 j))+
          (orderPosition P j.val:ℤ)*sampleOrder i t a j.val := by
    unfold sampleVector
    rw [dif_pos j.isLt,convDigit_code]
  simp_rw [he,sum_add_distrib]
  have hf : (∑ j:Fin (i+2),(orderPosition P j.val:ℤ)*sampleOrder i t a j.val)=
      (∑j:Fin i,(orderPosition P j.val:ℤ)*((a.1.2 j).val+1:ℕ))+
        (orderPosition P i:ℤ)*(a.2.val+1:ℕ)+(orderPosition P (i+1):ℤ)*t := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    have hE (j:Fin i) : sampleOrder i t a j.val=((a.1.2 j).val+1:ℕ) := by
      unfold sampleOrder
      rw [dif_pos j.isLt]
    simp_rw [hE]
    simp [sampleOrder]
  rw [hf]
  ring

theorem sampleVector_phase (i:ℕ) (t:ℤ) (a:OffsetSample.{convU} i×RecentBlank.{convU} i)
    (h:mixedOffsetWeight i true a≠0) :
    ‖circleCharacter (blockPrefixLabel stageDim stageLabel (i+2) (sampleVector i t a))-
      circleCharacter (alternatingPhase (i+1))‖ < 1/100 := by
  unfold blockPrefixLabel
  have he (j:Fin (i+2)) : stageLabel j.val (sampleVector i t a j.val)=
      ZMod.toAddCircle (masterLabel (convergenceTable j.val) (a.1.1 j)) := by
    unfold sampleVector stageLabel
    rw [dif_pos j.isLt,convDigit_label]
  simp_rw [he]
  rw [Fin.sum_univ_castSucc]
  change ‖circleCharacter (previousLabel i (Fin.init a.1.1)+
     ZMod.toAddCircle (masterLabel (convergenceTable (i+1)) (a.1.1 (Fin.last (i+1)))))-_‖ < _
  rw [mixedOffsetWeight_support_label i a h]
  exact phaseDigit_close _ _ _

end PTZ.R564R566
