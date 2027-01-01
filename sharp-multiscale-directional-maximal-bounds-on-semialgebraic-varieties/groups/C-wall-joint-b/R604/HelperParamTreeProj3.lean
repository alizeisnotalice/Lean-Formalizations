module
public import R604.HelperParamTreeCombine
public import R604.HelperParamWidenProj

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

theorem paramTreeStepZero_domain {m n b D fuel:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative):
    (paramTreeStepZero (fuel:=fuel) P Q).P.S=Q.zeroExpr.denotation:=by
  unfold paramTreeStepZero
  rw [ParamChainTerminal.widen_domain (D:=paramTerminalBudget m n D) (E:=paramTreeDegree m n (fuel+1) D) (P.zeroTerminal Q) (paramTreeDegree_left m n fuel D)]
  rfl

end
end R604
