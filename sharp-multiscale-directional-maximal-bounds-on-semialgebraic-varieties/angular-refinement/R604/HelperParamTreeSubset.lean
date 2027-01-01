module
public import R604.HelperParamTreeCombine
public import R604.HelperParamTreeProj6
public import R604.HelperParamTreeProj3
public import R604.HelperParamTreeProj0

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 256
theorem paramTreeStepsubset {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i))):
    ∀W∈(paramTreeStepZero (fuel:=fuel) P Q::(paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves))),W.P.S⊆P.S:=by
  intro W hW
  rcases List.mem_cons.mp hW with rfl|hW
  · rw [paramTreeStepZero_domain]
    exact Q.zeroExpr_subset
  · obtain ⟨i,q,hq,he⟩:=(paramTreeStepList_member (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves) W).mp hW
    rw [←he,paramTreeStepChild_domain]
    have H: q.P.S⊆(P.extend Q i.1 i.2 (R i)).S:=(T i).subset q hq
    rw [paramTreeExtend_domain] at H
    exact H.trans (Q.branch_subset i.1 i.2)

end
end R604
