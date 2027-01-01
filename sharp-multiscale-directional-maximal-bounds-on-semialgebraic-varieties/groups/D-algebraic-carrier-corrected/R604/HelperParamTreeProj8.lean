module
public import R604.HelperParamTreeCombine

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

theorem paramTreeExtend_weight {m n b D:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)(i:Fin n)(σ:Bool)
    (R:ParamNormalizedRecipe Q i σ):
    (P.extend Q i σ R).K=max P.K (scalarLogderConstant (paramDerivativeBudget m D+1)):=by
  unfold ParamChainPrefix.extend
  rfl

end
end R604
