module
public import R604.HelperParamTreeCombine
public import R604.HelperParamWidenProj

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

theorem paramTreeStepChild_first {m n D fuel:ℕ}(q:ParamChainTerminal m n (paramTreeDegree m n fuel (paramChainExtendBudget m n D))):
    (paramTreeStepChild (m:=m) (n:=n) (D:=D) (fuel:=fuel) q).P.X 0=q.P.X 0:=by
  unfold paramTreeStepChild
  exact ParamChainTerminal.widen_first (D:=paramTreeDegree m n fuel (paramChainExtendBudget m n D)) (E:=paramTreeDegree m n (fuel+1) D) q (paramTreeDegree_right m n fuel D)

end
end R604
