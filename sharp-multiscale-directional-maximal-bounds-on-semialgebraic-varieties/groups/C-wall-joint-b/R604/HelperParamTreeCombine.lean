module
public import R604.HelperParamChainTreeBase

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 500000

def paramTreeStepCut {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i))):
    ParamCut m (paramTreeCutWidth m n (fuel+1) D) (paramTreeCutCount m n (fuel+1) D):=
  Q.cut.union (ParamCut.family (fun i:Fin n×Bool=>(T i).cut))

theorem paramTreeStepCut_exact {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (R:∀i:Fin n×Bool,ParamNormalizedRecipe Q i.1 i.2)
    (T:∀i:Fin n×Bool,ParamChainTree m n (b+1) (paramChainExtendBudget m n D) fuel (P.extend Q i.1 i.2 (R i)))
    (y:Ambient m)(t:ℝ):
    t∈(paramTreeStepCut P Q R T).cuts y↔t∈Q.cut.cuts y∨∃i:Fin n×Bool,t∈(T i).cut.cuts y:=by
  change t∈Q.cut.cuts y∪((Finset.univ:Finset (Fin n×Bool)).biUnion fun i=>(T i).cut.cuts y)↔_
  simp

theorem paramTreeDegree_left (m n fuel D:ℕ):paramTerminalBudget m n D≤paramTreeDegree m n (fuel+1) D:=by
  change paramTerminalBudget m n D≤paramTerminalBudget m n D+paramTreeDegree m n fuel (paramChainExtendBudget m n D)
  omega

theorem paramTreeDegree_right (m n fuel D:ℕ):
    paramTreeDegree m n fuel (paramChainExtendBudget m n D)≤paramTreeDegree m n (fuel+1) D:=by
  change _≤paramTerminalBudget m n D+paramTreeDegree m n fuel (paramChainExtendBudget m n D)
  omega

def paramTreeStepZero {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative):
    ParamChainTerminal m n (paramTreeDegree m n (fuel+1) D):=
  (P.zeroTerminal Q).widen (paramTreeDegree_left m n fuel D)

def paramTreeStepChild {m n D fuel:ℕ}(q:ParamChainTerminal m n (paramTreeDegree m n fuel (paramChainExtendBudget m n D))):
    ParamChainTerminal m n (paramTreeDegree m n (fuel+1) D):=
  q.widen (paramTreeDegree_right m n fuel D)

def paramTreeStepList {m n D fuel:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n fuel (paramChainExtendBudget m n D)))):
    List (ParamChainTerminal m n (paramTreeDegree m n (fuel+1) D)):=
  (Finset.univ:Finset (Fin n×Bool)).toList.flatMap (fun i=>(L i).map (paramTreeStepChild (m:=m) (n:=n) (D:=D) (fuel:=fuel)))

theorem paramTreeStepList_member {m n D fuel:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n fuel (paramChainExtendBudget m n D))))
    (W:ParamChainTerminal m n (paramTreeDegree m n (fuel+1) D)):
    W∈paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) L↔∃i:Fin n×Bool,∃q∈L i,paramTreeStepChild (m:=m) (n:=n) (D:=D) (fuel:=fuel) q=W:=by
  unfold paramTreeStepList
  simp only [List.mem_flatMap,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]

theorem paramTreeStepList_length {m n D fuel:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n fuel (paramChainExtendBudget m n D))))
    (h:∀i,(L i).length≤paramTreeLeafCount n fuel):
    (paramTreeStepList (m:=m) (n:=n) (D:=D) (fuel:=fuel) L).length≤Fintype.card (Fin n×Bool)*paramTreeLeafCount n fuel:=by
  unfold paramTreeStepList
  have H:=list_flatMap_length_uniform ((Finset.univ:Finset (Fin n×Bool)).toList)
    (fun i=>(L i).map (paramTreeStepChild (m:=m) (n:=n) (D:=D) (fuel:=fuel))) (paramTreeLeafCount n fuel)
    (fun i _=>by rw [List.length_map];exact h i)
  simpa only [Finset.length_toList,Finset.card_univ] using H

end
end R604
