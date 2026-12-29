module
public import R532.ActualSPGreedyPhysicalBlock
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spGreedyPhysicalList (N K B:ℕ)(b e:ℕ→ℕ):ℕ→List SPPhysicalBlock
  | 0=>[]
  | i+1=>
    if 0<spGreedyLen (spGoodWeight N K b e) B (spGoodLevels N K e).card i then
      spGreedyPhysicalBlock N K B b e i :: spGreedyPhysicalList N K B b e i
    else spGreedyPhysicalList N K B b e i

def spPhysicalMSum : List SPPhysicalBlock→ℕ
  | []=>0
  | Q::rest=>Q.m+spPhysicalMSum rest

def spPhysicalExpSum (b:ℕ→ℕ):List SPPhysicalBlock→ℕ
  | []=>0
  | Q::rest=>Q.exp b+spPhysicalExpSum b rest

/-- The exact coarse-to-fine grouped block list, with genuine
adjacency and both global gain and mass-loss ledgers. -/
theorem spGreedyPhysicalList_spec (N K B:ℕ)(b e:ℕ→ℕ)(hB:100≤B):
    ∀i,
      let t:=(spGoodLevels N K e).card
      let w:=spGoodWeight N K b e
      let a:=spGreedyPos w B t i
      let Qs:=spGreedyPhysicalList N K B b e i
      spPhysicalBlocksValid N (spGoodEnum N K e 0) b Qs (spGoodEnum N K e a)∧
      Qs.length≤ i∧
      B*a≤ 2*spPhysicalMSum Qs+i∧
      100*spWeightSum b (spGoodEnum N K e 0) (spGoodEnum N K e a)≤ 100*spPhysicalExpSum b Qs+B*a+100*i∧
      ∀Q∈Qs,∃j < i,Q=spGreedyPhysicalBlock N K B b e j∧0<spGreedyLen w B t j:=by
  intro i
  induction i with
  |zero=>simp [spGreedyPhysicalList,spGreedyPos,spPhysicalBlocksValid,spPhysicalMSum,spPhysicalExpSum,spWeightSum]
  |succ i ih=>
    dsimp only at ih ⊢
    let t:=(spGoodLevels N K e).card
    let w:=spGoodWeight N K b e
    let a:=spGreedyPos w B t i
    let r:=spGreedyLen w B t i
    let Qs:=spGreedyPhysicalList N K B b e i
    let Q:=spGreedyPhysicalBlock N K B b e i
    change spPhysicalBlocksValid N (spGoodEnum N K e 0) b Qs (spGoodEnum N K e a)∧
      Qs.length≤ i∧B*a≤ 2*spPhysicalMSum Qs+i∧
      100*spWeightSum b (spGoodEnum N K e 0) (spGoodEnum N K e a)≤ 100*spPhysicalExpSum b Qs+B*a+100*i∧
      (∀Q∈Qs,∃j < i,Q=spGreedyPhysicalBlock N K B b e j∧0<spGreedyLen w B t j) at ih
    obtain ⟨hChain,hLen,hGain,hLoss,hMem⟩:=ih
    have hPos:spGreedyPos w B t (i+1)=a+r:=rfl
    by_cases hr:0<r
    · have hList:spGreedyPhysicalList N K B b e (i+1)=Q::Qs:=by unfold spGreedyPhysicalList;rw [if_pos hr]
      have hS:=spGreedyPhysicalBlock_spec N K B b e i hB hr
      dsimp only at hS
      change Q.lower≤ Q.middle∧Q.middle<Q.upper∧Q.upper≤ N∧Q.m≤ Q.exp b∧
        B*r≤ 2*Q.m+1∧100*spWeightSum b Q.lower Q.upper≤ 100*Q.exp b+B*r+100∧_ at hS
      obtain ⟨h1,h2,h3,hm,hg,hl,hGeom⟩:=hS
      change spPhysicalBlocksValid N (spGoodEnum N K e 0) b (spGreedyPhysicalList N K B b e (i+1))
        (spGoodEnum N K e (spGreedyPos w B t (i+1)))∧_ 
      rw [hPos,hList]
      refine ⟨?_,?_,?_,?_,?_⟩
      · exact ⟨rfl,h1,h2,h3,hm,hChain⟩
      · simp only [List.length_cons];omega
      · simp only [spPhysicalMSum,Nat.mul_add]
        omega
      · have hA:spGoodEnum N K e 0≤ spGoodEnum N K e a:=
          spGoodEnum_mono (Nat.zero_le a) (spGreedyPos_le w B t i)
        have hAR:a+r≤ t:=by have H:=spGreedyPos_le w B t (i+1);rwa [hPos] at H
        have hAB:spGoodEnum N K e a≤ spGoodEnum N K e (a+r):=
          spGoodEnum_mono (by omega) hAR
        have hSplit:=spWeightSum_split b hA hAB
        change 100*spWeightSum b (spGoodEnum N K e a) (spGoodEnum N K e (a+r))≤ 100*Q.exp b+B*r+100 at hl
        simp only [spPhysicalExpSum,Nat.mul_add]
        rw [←hSplit,Nat.mul_add]
        omega
      · intro Q' hQ'
        rcases List.mem_cons.mp hQ' with he|hOld
        · exact ⟨i,by omega,he,hr⟩
        · obtain ⟨j,hj,he,hPos⟩:=hMem Q' hOld
          exact ⟨j,by omega,he,hPos⟩
    · have h0:r=0:=by omega
      have hList:spGreedyPhysicalList N K B b e (i+1)=Qs:=by unfold spGreedyPhysicalList;rw [if_neg hr]
      have hPos0:spGreedyPos w B t (i+1)=a:=by rw [hPos,h0,add_zero]
      change spPhysicalBlocksValid N (spGoodEnum N K e 0) b (spGreedyPhysicalList N K B b e (i+1))
        (spGoodEnum N K e (spGreedyPos w B t (i+1)))∧_
      rw [hPos0,hList]
      exact ⟨hChain,by omega,by omega,by omega,fun Q' hQ'=>by obtain ⟨j,hj,he,hn⟩:=hMem Q' hQ';exact ⟨j,by omega,he,hn⟩⟩

end
end R532
