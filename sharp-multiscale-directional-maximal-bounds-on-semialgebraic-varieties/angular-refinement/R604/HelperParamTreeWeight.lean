module
public import R604.HelperParamTreeCombine
public import R604.HelperParamTreeProj8
public import R604.HelperParamTreeProj5
public import R604.HelperParamTreeProj2

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 256
theorem paramTreeStepweight {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i))):
    ∀W∈(paramTreeStepZero (fuel:=fuel) P Q::(paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves))),W.P.K≤paramTreeWeightBound m n (fuel+1) D P.K:=by
  intro W hW
  rcases List.mem_cons.mp hW with rfl|hW
  · rw [paramTreeStepZero_weight]
    change P.K≤max P.K _
    exact le_max_left _ _
  · obtain ⟨i,q,hq,he⟩:=(paramTreeStepList_member (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves) W).mp hW
    rw [←he,paramTreeStepChild_weight]
    have H: q.P.K≤paramTreeWeightBound m n fuel (paramChainExtendBudget m n D) (P.extend Q i.1 i.2 (R i)).K:=(T i).weight_le q hq
    rw [paramTreeExtend_weight] at H
    change q.P.K≤max P.K _
    exact H.trans (le_max_right _ _)

end
end R604
