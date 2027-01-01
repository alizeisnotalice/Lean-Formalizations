module
public import R604.HelperParamInitialTreeProj

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 800000

theorem actual_param_initial_tree_from_children {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (hn:0<n)(Q:ParamPivotData m n D S f)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n 0 (paramNormalizeBudget m n D) n (R i).initial):
    Nonempty (ParamInitialTree m n D S f):=by
  let C:ParamCut m (paramInitialTreeWidth m n D) (paramInitialTreeCount m n D):=
    Q.cut.union (ParamCut.family (fun i:Fin n×Bool=>(T i).cut))
  let Z:=paramInitialTreeZero Q hn
  let L:=paramInitialTreeList (m:=m) (n:=n) (D:=D) (fun i=>(T i).leaves)
  have hLen:=paramInitialTreeList_length (m:=m) (n:=n) (D:=D) (fun i=>(T i).leaves) (fun i=>(T i).length_le)
  have hMem:=paramInitialTreeList_mem (m:=m) (n:=n) (D:=D) (fun i=>(T i).leaves)
  refine ⟨⟨C,Z::L,?_,?_,?_,?_,?_⟩⟩
  · change L.length+1≤1+Fintype.card (Fin n×Bool)*paramTreeLeafCount n n
    simpa only [Nat.add_comm] using Nat.add_le_add_right hLen 1
  · intro W hW
    rcases List.mem_cons.mp hW with rfl|hW
    · change Z.P.S⊆S
      rw [paramInitialTreeZero_domain]
      exact Q.zeroExpr_subset
    · obtain ⟨i,q,hq,he⟩:=(hMem W).mp hW
      rw [←he,paramInitialTreeChild_domain]
      have H: q.P.S⊆(R i).initial.S:=(T i).subset q hq
      rw [paramInitialRecipe_domain] at H
      exact H.trans (Q.branch_subset i.1 i.2)
  · intro W hW y t ht
    rcases List.mem_cons.mp hW with rfl|hW
    · refine ⟨0,?_⟩
      rw [zero_smul]
      change t∈paramFiber Z.P.S y at ht
      rw [paramInitialTreeZero_domain] at ht
      ext i
      exact ((Q.zeroExpr_exact y t).mp ht).2.2 i
    · obtain ⟨i,q,hq,he⟩:=(hMem W).mp hW
      have htq:t∈paramFiber q.P.S y:=by rw [←he,paramInitialTreeChild_domain] at ht;exact ht
      have hti:t∈paramFiber (R i).initial.S y:=(T i).subset q hq htq
      refine ⟨paramWeight f i.1 i.2 (cadTuplePoint y ![t]),?_⟩
      rw [←he]
      unfold ParamChainPrefix.vector
      rw [paramInitialTreeChild_first,(T i).first q hq]
      exact (R i).initial_original y t hti
  · intro W hW
    rcases List.mem_cons.mp hW with rfl|hW
    · change Z.P.K≤paramInitialTreeWeight m n D
      rw [paramInitialTreeZero_weight]
      exact le_max_left _ _
    · obtain ⟨i,q,hq,he⟩:=(hMem W).mp hW
      rw [←he,paramInitialTreeChild_weight]
      have hqK: q.P.K≤paramTreeWeightBound m n n (paramNormalizeBudget m n D) (R i).initial.K:=(T i).weight_le q hq
      rw [paramInitialRecipe_weight] at hqK
      exact hqK.trans (le_max_right _ _)
  · intro y a c hac hI hNo
    change (∀t∈Ioo a c,t∉Q.cut.cuts y∪((Finset.univ:Finset (Fin n×Bool)).biUnion fun i=>(T i).cut.cuts y)) at hNo
    have hQ:∀t∈Ioo a c,t∉Q.cut.cuts y:=fun t ht hc=>hNo t ht (Finset.mem_union_left _ hc)
    have hT:∀i:Fin n×Bool,∀t∈Ioo a c,t∉(T i).cut.cuts y:=by
      intro i t ht hi
      exact hNo t ht (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩))
    rcases Q.pivot_on_interval hn y hac hI hQ with hz|⟨i,σ,hbr⟩
    · refine ⟨Z,List.mem_cons_self ..,?_⟩
      rw [paramInitialTreeZero_domain]
      intro t ht
      exact (Q.zeroExpr_exact y t).mpr ⟨hQ t ht,hI ht,hz t ht⟩
    · let j:Fin n×Bool:=(i,σ)
      have hJ:Ioo a c⊆paramFiber (R j).initial.S y:=by
        rw [paramInitialRecipe_domain]
        intro t ht
        exact (Q.branchExpr_exact i σ y t).mpr ⟨hQ t ht,hI ht,hbr t ht⟩
      obtain ⟨W,hW,hWt⟩:=(T j).cover y a c hac hJ (hT j)
      let U:=paramInitialTreeChild (m:=m) (n:=n) (D:=D) W
      refine ⟨U,List.mem_cons_of_mem _ ?_,?_⟩
      · exact (hMem U).mpr ⟨j,W,hW,rfl⟩
      · unfold U
        rw [paramInitialTreeChild_domain]
        exact hWt

theorem actual_param_initial_tree {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (hn:0<n)(A:Fin n→SAExpr (m+2))(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,ParamScalarFormula S (f i) (A i)):
    Nonempty (ParamInitialTree m n D S f):=by
  obtain ⟨P⟩:=actual_param_pivot_queries hn f A hAS hAD hA
  let Q:ParamPivotData m n D S f:=⟨A,hAS,hAD,hA,P⟩
  let R (i:Fin n×Bool):=Classical.choice (Q.actual_normalized_recipe i.1 i.2)
  let T (i:Fin n×Bool):=Classical.choice (actual_param_chain_tree m n hn n (R i).initial (by omega))
  exact actual_param_initial_tree_from_children hn Q R T

end
end R604
