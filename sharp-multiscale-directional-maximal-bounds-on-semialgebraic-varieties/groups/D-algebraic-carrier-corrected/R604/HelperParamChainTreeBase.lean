module
public import R604.HelperParamChainTerminal

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

def ParamCut.empty (m:ℕ):ParamCut m 2 0 where
  expr:=.neg (.eqZero 0)
  cuts:=fun _=>∅
  size_le:=by simp [SAExpr.size]
  degree_le:=by simp [SAExpr.degree]
  card_le:=by simp
  exact_at:=by simp [SAExpr.holds,saEval]

def paramTreeDegree (m n:ℕ):ℕ→ℕ→ℕ
  | 0,D=>D
  | fuel+1,D=>paramTerminalBudget m n D+paramTreeDegree m n fuel (paramChainExtendBudget m n D)

def paramTreeCutWidth (m n:ℕ):ℕ→ℕ→ℕ
  | 0,_=>2
  | fuel+1,D=>let B:=paramTreeCutWidth m n fuel (paramChainExtendBudget m n D)
    paramPivotCutWidth m n (paramDerivativeBudget m D)+(1+Fintype.card (Fin n×Bool)*(B+1)+B)+1

def paramTreeCutCount (m n:ℕ):ℕ→ℕ→ℕ
  | 0,_=>0
  | fuel+1,D=>paramPivotCutCount m n (paramDerivativeBudget m D)+
    Fintype.card (Fin n×Bool)*paramTreeCutCount m n fuel (paramChainExtendBudget m n D)

def paramTreeLeafCount (n:ℕ):ℕ→ℕ
  | 0=>0
  | fuel+1=>1+Fintype.card (Fin n×Bool)*paramTreeLeafCount n fuel

def paramLogK (m D:ℕ):ℕ:=20*(((paramDerivativeBudget m D+1)^2)+1)^4

theorem paramLogK_cast (m D:ℕ):((paramLogK m D:ℕ):ℝ)=scalarLogderConstant (paramDerivativeBudget m D+1):=by
  unfold paramLogK scalarLogderConstant
  push_cast
  rfl

def paramTreeWeightBound (m n:ℕ):ℕ→ℕ→ℝ→ℝ
  | 0,_,K=>K
  | fuel+1,D,K=>max K (paramTreeWeightBound m n fuel (paramChainExtendBudget m n D) (max K (scalarLogderConstant (paramDerivativeBudget m D+1))))

structure ParamChainTree (m n b D fuel:ℕ)(P:ParamChainPrefix m n b D) where
  cut:ParamCut m (paramTreeCutWidth m n fuel D) (paramTreeCutCount m n fuel D)
  leaves:List (ParamChainTerminal m n (paramTreeDegree m n fuel D))
  length_le:leaves.length≤paramTreeLeafCount n fuel
  subset:∀T∈leaves,T.P.S⊆P.S
  first:∀T∈leaves,T.P.X 0=P.X 0
  weight_le:∀T∈leaves,T.P.K≤paramTreeWeightBound m n fuel D P.K
  cover:∀y a c,a<c→Ioo a c⊆paramFiber P.S y→(∀t∈Ioo a c,t∉cut.cuts y)→∃T∈leaves,Ioo a c⊆paramFiber T.P.S y

theorem list_flatMap_length_uniform {α β:Type*}(L:List α)(F:α→List β)(N:ℕ)
    (h:∀x∈L,(F x).length≤N):(L.flatMap F).length≤L.length*N:=by
  induction L with
  | nil=>simp
  | cons a l ih=>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul]
    have ha:=h a (List.mem_cons_self ..)
    have hl:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    omega


end
end R604
