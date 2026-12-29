module
public import R532.ActualCFJLZFirstHeavySelection
public import R532.ActualCFJLZTreeStieltjes

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def freeFrequencyNodes (T:BetaFrequencyTree)(R:Finset FrequencyNode):Finset FrequencyNode:=
  T.nodes.filter (fun I=>∀J∈R,Disjoint (T.nodeInterval I) (T.nodeInterval J))

def freeFrequencyPieces (T:BetaFrequencyTree)(R:Finset FrequencyNode):Finset FrequencyNode:=
  maximalFrequencyRecords T (freeFrequencyNodes T R)

theorem BetaFrequencyTree.node_mem_leaf_ancestor (T:BetaFrequencyTree){I:FrequencyNode}
    (hI:T.validNode I){x:ℝ}(hx:x∈Ico (-2:ℝ) 2)(hIx:x∈T.nodeInterval I):
    ∃L:FrequencyNode,T.validNode L ∧ L.1=0 ∧ x∈T.nodeInterval L ∧ T.ancestor L I:=by
  let k:=axisKey (-2) (4/T.H) x
  have hk:0≤k:=Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hx.1) (by positivity [T.H_pos]))
  let L:FrequencyNode:=(0,k.toNat)
  have hK:(L.2:ℤ)=k:=Int.toNat_of_nonneg hk
  have H: -2+(L.2:ℝ)*(4/T.H)≤x ∧ x< -2+(L.2:ℝ)*(4/T.H)+4/T.H:=by
    have HH:axisKey (-2) (4/T.H) x=(L.2:ℤ):=hK.symm
    exact (axisKey_eq_iff (div_pos (by norm_num) T.H_pos) (-2) x L.2).mp HH
  have hLx:x∈T.nodeInterval L:=by
    change -2+4*(L.2:ℝ)/T.scale 0≤x ∧ x< -2+4*((L.2:ℝ)+1)/T.scale 0
    rw [T.scale_zero]
    constructor <;> linarith only [H.1,H.2,show (L.2:ℝ)*(4/T.H)=4*(L.2:ℝ)/T.H by ring,
      show 4*((L.2:ℝ)+1)/T.H=(L.2:ℝ)*(4/T.H)+4/T.H by ring]
  have hL:T.validNode L:=by
    refine ⟨Nat.zero_le _,?_⟩
    have hh: (L.2:ℝ)<T.H:=by
      have H1:4*(L.2:ℝ)/T.H<4:=by linarith only [H.1,hx.2,show (L.2:ℝ)*(4/T.H)=4*(L.2:ℝ)/T.H by ring]
      have := (div_lt_iff₀ T.H_pos).mp H1
      linarith
    exact_mod_cast (show (L.2:ℝ)<(T.nodeCount 0:ℝ) by simpa [BetaFrequencyTree.nodeCount,BetaFrequencyTree.H] using hh)
  refine ⟨L,hL,rfl,hLx,?_⟩
  rcases T.node_laminar hL.1 hI.1 with h|h|h
  · exact h
  · have he:I.1=0:=by have:=h.1;change I.1≤0 at this;omega
    have HE:I=L:=Prod.ext he (by simpa [L,he] using h.2)
    rw [HE]
    exact T.ancestor_refl _
  · exact (Set.disjoint_left.mp h hLx hIx).elim

theorem BetaFrequencyTree.root_interval (T:BetaFrequencyTree):T.nodeInterval (T.depth,0)=Ico (-2:ℝ) 2:=by
  simp [BetaFrequencyTree.nodeInterval,BetaFrequencyTree.interval,BetaFrequencyTree.left,BetaFrequencyTree.right,BetaFrequencyTree.scale]
  norm_num

theorem freeFrequencyPieces_cover (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    (hR:∀J∈R,T.validNode J){x:ℝ}(hx:x∈Ico (-2:ℝ) 2)
    (hOut:∀J∈R,x∉T.nodeInterval J):
    ∃P∈freeFrequencyPieces T R,x∈T.nodeInterval P:=by
  obtain ⟨I,hI,hI0,hIx,_⟩:=T.node_mem_leaf_ancestor T.root_valid hx (by simpa [T.root_interval] using hx)
  have hFree:I∈freeFrequencyNodes T R:=by
    apply Finset.mem_filter.mpr
    refine ⟨(T.nodes_mem_iff I).mpr hI,?_⟩
    intro J hJ
    rcases T.node_laminar hI.1 (hR J hJ).1 with h|h|h
    · exact (hOut J hJ (T.ancestor_interval h (hR J hJ).1 hIx)).elim
    · have he:J.1=I.1:=by have:=h.1;omega
      have HE:J=I:=Prod.ext he (by simpa [he] using h.2)
      exact (hOut J hJ (HE ▸ hIx)).elim
    · exact h
  obtain ⟨P,hP,hA⟩:=maximalFrequencyRecords_cover T (freeFrequencyNodes T R) I hFree
  exact ⟨P,hP,T.ancestor_interval hA ((T.nodes_mem_iff P).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).1 hIx⟩

theorem freeFrequencyPieces_valid (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    {I:FrequencyNode}(hI:I∈freeFrequencyPieces T R):T.validNode I:=
  (T.nodes_mem_iff I).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).1

theorem freeFrequencyPieces_disjoint (T:BetaFrequencyTree)(R:Finset FrequencyNode):
    (↑(freeFrequencyPieces T R):Set FrequencyNode).PairwiseDisjoint T.nodeInterval:=
  maximalFrequencyRecords_disjoint T (freeFrequencyNodes T R)
    (fun I hi=>((T.nodes_mem_iff I).mp (Finset.mem_filter.mp hi).1).1)

theorem freeFrequencyPieces_disjoint_record (T:BetaFrequencyTree)(R:Finset FrequencyNode)
    {P J:FrequencyNode}(hP:P∈freeFrequencyPieces T R)(hJ:J∈R):
    Disjoint (T.nodeInterval P) (T.nodeInterval J):=
  (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).2 J hJ

end R532.CFJLZSelection
