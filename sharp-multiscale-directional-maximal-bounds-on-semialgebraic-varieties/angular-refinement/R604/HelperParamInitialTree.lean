module
public import R604.HelperParamChainTree
public import R604.HelperParamInitialZero
public import R604.HelperParamChainInitial
public import R604.HelperParamWidenProj

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

def paramInitialTreeDegree (m n D:ℕ):ℕ:=
  (paramZeroBranchBudget m n D+2)+paramTreeDegree m n n (paramNormalizeBudget m n D)

def paramInitialTreeWidth (m n D:ℕ):ℕ:=
  paramPivotCutWidth m n D+(1+Fintype.card (Fin n×Bool)*(paramTreeCutWidth m n n (paramNormalizeBudget m n D)+1)+
    paramTreeCutWidth m n n (paramNormalizeBudget m n D))+1

def paramInitialTreeCount (m n D:ℕ):ℕ:=
  paramPivotCutCount m n D+Fintype.card (Fin n×Bool)*paramTreeCutCount m n n (paramNormalizeBudget m n D)

def paramInitialTreeLeafCount (n:ℕ):ℕ:=1+Fintype.card (Fin n×Bool)*paramTreeLeafCount n n

def paramInitialTreeWeight (m n D:ℕ):ℝ:=max 1 (paramTreeWeightBound m n n (paramNormalizeBudget m n D) 1)

structure ParamInitialTree (m n D:ℕ)(S:Set (Ambient (m+1)))(f:Fin n→Ambient (m+1)→ℝ) where
  cut:ParamCut m (paramInitialTreeWidth m n D) (paramInitialTreeCount m n D)
  leaves:List (ParamChainTerminal m n (paramInitialTreeDegree m n D))
  length_le:leaves.length≤paramInitialTreeLeafCount n
  subset:∀T∈leaves,T.P.S⊆S
  scale:∀T∈leaves,∀y t,t∈paramFiber T.P.S y→∃c:ℝ,
    curveCoordVector (fun j=>paramFiberFun (f j) y) t=c • T.P.vector 0 y t
  weight_le:∀T∈leaves,T.P.K≤paramInitialTreeWeight m n D
  cover:∀y a c,a<c→Ioo a c⊆paramFiber S y→(∀t∈Ioo a c,t∉cut.cuts y)→
    ∃T∈leaves,Ioo a c⊆paramFiber T.P.S y

theorem paramInitialTreeDegree_left (m n D:ℕ):paramZeroBranchBudget m n D+2≤paramInitialTreeDegree m n D:=by
  unfold paramInitialTreeDegree
  omega

theorem paramInitialTreeDegree_right (m n D:ℕ):paramTreeDegree m n n (paramNormalizeBudget m n D)≤paramInitialTreeDegree m n D:=by
  unfold paramInitialTreeDegree
  omega

def paramInitialTreeZero {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotData m n D S f)(hn:0<n):ParamChainTerminal m n (paramInitialTreeDegree m n D):=
  (Q.initialZero hn).widen (paramInitialTreeDegree_left m n D)

def paramInitialTreeChild {m n D:ℕ}(T:ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))):
    ParamChainTerminal m n (paramInitialTreeDegree m n D):=
  T.widen (paramInitialTreeDegree_right m n D)

def paramInitialTreeList {m n D:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D)))):
    List (ParamChainTerminal m n (paramInitialTreeDegree m n D)):=
  (Finset.univ:Finset (Fin n×Bool)).toList.flatMap (fun i=>(L i).map (paramInitialTreeChild (m:=m) (n:=n) (D:=D)))

theorem paramInitialTreeList_mem {m n D:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))))
    (W:ParamChainTerminal m n (paramInitialTreeDegree m n D)):
    W∈paramInitialTreeList (m:=m) (n:=n) (D:=D) L↔∃i:Fin n×Bool,∃q∈L i,paramInitialTreeChild (m:=m) (n:=n) (D:=D) q=W:=by
  simp only [paramInitialTreeList,List.mem_flatMap,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]

theorem paramInitialTreeList_length {m n D:ℕ}(L:Fin n×Bool→List (ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))))
    (h:∀i,(L i).length≤paramTreeLeafCount n n):
    (paramInitialTreeList (m:=m) (n:=n) (D:=D) L).length≤Fintype.card (Fin n×Bool)*paramTreeLeafCount n n:=by
  unfold paramInitialTreeList
  have H:=list_flatMap_length_uniform ((Finset.univ:Finset (Fin n×Bool)).toList)
    (fun i=>(L i).map (paramInitialTreeChild (m:=m) (n:=n) (D:=D))) (paramTreeLeafCount n n)
    (fun i _=>by rw [List.length_map];exact h i)
  simpa only [Finset.length_toList,Finset.card_univ] using H

end
end R604
