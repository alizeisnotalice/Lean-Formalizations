module
public import R604.HelperParamTreeCombine
public import R604.HelperParamTreeProj7
public import R604.HelperParamTreeProj4
public import R604.HelperParamTreeProj1

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 256
theorem paramTreeStepfirst {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i))):
    ∀W∈(paramTreeStepZero (fuel:=fuel) P Q::(paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves))),W.P.X 0=P.X 0:=by
  intro W hW
  rcases List.mem_cons.mp hW with rfl|hW
  · exact paramTreeStepZero_first P Q
  · obtain ⟨i,q,hq,he⟩:=(paramTreeStepList_member (m:=m) (n:=n) (D:=D) (fuel:=fuel) (fun i=>(T i).leaves) W).mp hW
    rw [←he,paramTreeStepChild_first,(T i).first q hq]
    exact paramTreeExtend_first P Q i.1 i.2 (R i)

end
end R604
