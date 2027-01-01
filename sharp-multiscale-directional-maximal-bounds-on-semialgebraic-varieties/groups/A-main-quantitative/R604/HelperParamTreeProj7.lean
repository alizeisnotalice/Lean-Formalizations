module
public import R604.HelperParamTreeCombine

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

theorem paramTreeExtend_first {m n b D:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)(i:Fin n)(σ:Bool)
    (R:ParamNormalizedRecipe Q i σ):
    (P.extend Q i σ R).X 0=P.X 0:=by
  change (if 0=b+1 then paramNormalized P.lastDerivative i σ else P.X 0)=P.X 0
  rw [if_neg (Nat.zero_ne_add_one b)]
end
end R604
