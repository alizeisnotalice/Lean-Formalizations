module
public import R564R566.ConvergenceStageChoice
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

universe convU

abbrev stageDim (i:ℕ) : ℕ := convDim (convergenceTable i)
def stageJmax (i:ℕ) : ℕ := stageJ (convergenceM.{convU} i) (i+3) 1
def stageDigits (i:ℕ) : Finset (Fin (stageDim i)→ℤ) :=
  convDigitSet (convergenceTable i) (stageJmax.{convU} i)

theorem stageDim_pos (i:ℕ) : 0 < stageDim i := by unfold stageDim convDim;omega

theorem stageJmax_pos (i:ℕ) : 0 < stageJmax.{convU} i :=
  (convergenceM_pos.{convU} i).trans_le (stageJ_bounds (convergenceM_pos.{convU} i) 1).1

theorem stageDigits_zero (i:ℕ) : 0∈stageDigits.{convU} i := mem_insert_self _ _

theorem stageDigits_mem (i:ℕ) (a:MasterSample (convergenceTable i)) (s:ℕ)
    (hs:0 < s) (hS:s ≤ stageJmax.{convU} i) :
    convDigit (convergenceTable i) a (s:ℤ)∈stageDigits.{convU} i := by
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨(a,⟨s-1,by omega⟩),mem_univ _,?_⟩
  congr 1
  change ((s-1+1:ℕ):ℤ)=(s:ℤ)
  omega

def stageA : CircleBlockFunctions stageDim := fun i=>convDigitA (convergenceTable i)
def stageB : CircleBlockFunctions stageDim := fun i=>convDigitB (convergenceTable i)
def stageLabel : CircleBlockLabels stageDim := fun i=>convDigitLabel (convergenceTable i)

theorem stageCircuit : BlockCircuit stageDim (stageDigits.{convU}) stageA stageB stageLabel := by
  intro i
  exact convDigitSet_circuit (convergenceTable i) (stageJmax.{convU} i)

def orderIndex (i:ℕ) : ℕ := blockIndex stageDim i (Fin.last (tensorBlockDim (convergenceTable i).r (2*(convergenceTable i).p-2)))

def orderPosition (P:ℕ→ℕ) (i:ℕ) : ℕ := P (orderIndex i)

theorem orderIndex_strict : StrictMono orderIndex := fun i j hij=>blockIndex_separated stageDim hij _ _

theorem blockOffset_ge_stage (i:ℕ) : i ≤ blockOffset stageDim i := by
  induction i with
  | zero=>simp [blockOffset]
  | succ i ih=>rw [blockOffset_succ];have h:=stageDim_pos i;omega

theorem stage_index_le (i:ℕ) : i ≤ orderIndex i := by
  unfold orderIndex blockIndex
  linarith [blockOffset_ge_stage i]

def stageVolumeBound (i:ℕ) : ℕ :=
  (convergenceM.{convU} i)*(convergenceM.{convU} (i-1))

def rankBudget (i:ℕ) : ℕ := 1+∑j∈range (i+1),stageVolumeBound.{convU} j

theorem rankBudget_mono : Monotone (rankBudget.{convU}) := by
  intro i j h
  unfold rankBudget
  gcongr

def convergenceGapRequest (F:ℕ→ℕ) (l:ℕ) : ℕ :=
  4*(1+(range (rankBudget.{convU} (l+1)+1)).sup F)

theorem convergenceGapRequest_bound (F:ℕ→ℕ) {i l q:ℕ} (hl:i ≤ l+1)
    (hq:q ≤ rankBudget.{convU} i) :
    2*F q < convergenceGapRequest.{convU} F l := by
  have hQ := hq.trans (rankBudget_mono.{convU} hl)
  have hF : F q ≤ (range (rankBudget.{convU} (l+1)+1)).sup F :=
    le_sup (f:=F) (mem_range.mpr (by omega))
  unfold convergenceGapRequest
  omega

structure ConvergenceGeometry (F:ℕ→ℕ) where
  b : ℕ→ℕ
  P₀ : ℕ
  P₀_pos : 0 < P₀
  radixLarge : ∀l,4*universalDigitBound stageDim (stageDigits.{convU}) l+1 < b l
  gapLarge : ∀l,convergenceGapRequest.{convU} F l < radixPos b P₀ l
  ν : ProbabilityMeasure PhaseSymbolSpace
  invariant : ∀h:ℤ×ℤ,MeasurePreserving (planeShift h) (ν:Measure PhaseSymbolSpace) ν
  phase : ∀ N (h:∀i,Fin (stageDim i)→ℤ),allowedBlockPrefix stageDim (stageDigits.{convU}) N h →
    ‖(∫ω,phaseOrigin₀ ω*phaseOrigin₁ (planeShift (blockPrefixCode stageDim (radixPos b P₀) N h,0) ω)*
        phaseOrigin₂ (planeShift (0,blockPrefixCode stageDim (radixPos b P₀) N h) ω) ∂(ν:Measure PhaseSymbolSpace))-
        circleCharacter (blockPrefixLabel stageDim stageLabel N h)‖ ≤ 2*(1/100:ℝ)

theorem convergenceGeometry_exists (F:ℕ→ℕ) : Nonempty (ConvergenceGeometry.{convU} F) := by
  obtain ⟨b,P₀,hP,hB,hF,hI,hEvent,hPhase⟩:=
    lemma_mixed_radix_embedding stageDim (stageDigits.{convU}) stageDigits_zero stageA stageB stageLabel stageCircuit
      (convergenceGapRequest.{convU} F) (1/6:ℝ) (1/100:ℝ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ν,hν,hn,hPhase⟩:=hPhase
  exact ⟨⟨b,P₀,hP,hB,hF,ν,hν,hPhase⟩⟩

def effectiveCode (P:ℕ→ℕ) (i:ℕ) : (Fin (convergenceTable i).r→Lattice (2*(convergenceTable i).p-2))→+ℤ where
  toFun h := ∑j:Fin (tensorBlockDim (convergenceTable i).r (2*(convergenceTable i).p-2)),
    (P (blockIndex stageDim i j.castSucc):ℤ)*tensorPack _ _ h j
  map_zero' := by simp [tensorPack]
  map_add' x y := by simp [tensorPack,mul_add,sum_add_distrib]

theorem convDigit_code (P:ℕ→ℕ) (i:ℕ) (a:MasterSample (convergenceTable i)) (s:ℤ) :
    blockLinearCode stageDim P i (convDigit (convergenceTable i) a s)=
      effectiveCode P i (masterEffective (convergenceTable i) a)+(orderPosition P i:ℤ)*s := by
  change (∑j:Fin (stageDim i),(P (blockIndex stageDim i j):ℤ)*convDigit (convergenceTable i) a s j)=_
  unfold stageDim
  rw [Fin.sum_univ_castSucc]
  simp only [convDim,convDigit,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

end PTZ.R564R566
