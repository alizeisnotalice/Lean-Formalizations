module
public import R604.HelperParamChainTerminal

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 300000

theorem ParamChainTerminal.widen_domain {m n D E:ℕ}(q:ParamChainTerminal m n D)(h:D≤E):
    (q.widen h).P.S=q.P.S:=rfl

theorem ParamChainTerminal.widen_first {m n D E:ℕ}(q:ParamChainTerminal m n D)(h:D≤E):
    (q.widen h).P.X 0=q.P.X 0:=rfl

theorem ParamChainTerminal.widen_weight {m n D E:ℕ}(q:ParamChainTerminal m n D)(h:D≤E):
    (q.widen h).P.K=q.P.K:=rfl

end
end R604
