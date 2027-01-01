module
public import R604.HelperParamTreeSubset
public import R604.HelperParamTreeFirst
public import R604.HelperParamTreeWeight

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 256
theorem param_chain_tree_step {m n b D fuel:ℕ}(hn:0<n)(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i))):
    Nonempty (ParamChainTree m n b D (fuel+1) P):=by
  let C:=paramTreeStepCut (fuel:=fuel) P Q R T
  let Z:=paramTreeStepZero (fuel:=fuel) P Q
  let L:=paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves)
  have hLen:=paramTreeStepList_length (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves) (fun i=>(T i).length_le)
  have hMem:=paramTreeStepList_member (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves)
  refine ⟨⟨C,Z::L,?_,?_,?_,?_,?_⟩⟩
  · change L.length+1≤1+Fintype.card (Fin n×Bool)*paramTreeLeafCount n fuel
    simpa only [Nat.add_comm] using Nat.add_le_add_right hLen 1
  · exact paramTreeStepsubset P Q R T
  · exact paramTreeStepfirst P Q R T
  · exact paramTreeStepweight P Q R T
  · intro y a c hac hI hNo
    have hQ:∀t∈Ioo a c,t∉Q.cut.cuts y:=fun t ht hc=>hNo t ht ((paramTreeStepCut_exact (fuel:=fuel) P Q R T y t).mpr (Or.inl hc))
    have hT:∀i:Fin n×Bool,∀t∈Ioo a c,t∉(T i).cut.cuts y:=by
      intro i t ht hi
      exact hNo t ht ((paramTreeStepCut_exact (fuel:=fuel) P Q R T y t).mpr (Or.inr ⟨i,hi⟩))
    rcases Q.pivot_on_interval hn y hac hI hQ with hz|⟨i,σ,hbr⟩
    · refine ⟨Z,List.mem_cons_self ..,?_⟩
      rw [paramTreeStepZero_domain]
      intro t ht
      exact (Q.zeroExpr_exact y t).mpr ⟨hQ t ht,hI ht,hz t ht⟩
    · let j:Fin n×Bool:=(i,σ)
      have hJ:Ioo a c⊆paramFiber (P.extend Q j.1 j.2 (R j)).S y:=by
        rw [paramTreeExtend_domain]
        intro t ht
        exact (Q.branchExpr_exact i σ y t).mpr ⟨hQ t ht,hI ht,hbr t ht⟩
      obtain ⟨W,hW,hWt⟩:=(T j).cover y a c hac hJ (hT j)
      let U:=paramTreeStepChild (m:=m) (n:=n) (D:=D) (fuel:=fuel) W
      refine ⟨U,List.mem_cons_of_mem _ ?_,?_⟩
      · exact (hMem U).mpr ⟨j,W,hW,rfl⟩
      · unfold U
        rw [paramTreeStepChild_domain]
        exact hWt


end
end R604
