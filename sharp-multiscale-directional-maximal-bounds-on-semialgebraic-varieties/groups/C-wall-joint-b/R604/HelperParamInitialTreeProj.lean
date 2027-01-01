module
public import R604.HelperParamInitialTree

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 600000

theorem paramInitialTreeChild_domain {m n D:ℕ}(q:ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))):
    (paramInitialTreeChild (m:=m) (n:=n) (D:=D) q).P.S=q.P.S:=by
  unfold paramInitialTreeChild
  exact ParamChainTerminal.widen_domain q (paramInitialTreeDegree_right m n D)

theorem paramInitialTreeChild_first {m n D:ℕ}(q:ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))):
    (paramInitialTreeChild (m:=m) (n:=n) (D:=D) q).P.X 0=q.P.X 0:=by
  unfold paramInitialTreeChild
  exact ParamChainTerminal.widen_first q (paramInitialTreeDegree_right m n D)

theorem paramInitialTreeChild_weight {m n D:ℕ}(q:ParamChainTerminal m n (paramTreeDegree m n n (paramNormalizeBudget m n D))):
    (paramInitialTreeChild (m:=m) (n:=n) (D:=D) q).P.K=q.P.K:=by
  unfold paramInitialTreeChild
  exact ParamChainTerminal.widen_weight q (paramInitialTreeDegree_right m n D)

theorem paramInitialTreeZero_domain {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotData m n D S f)(hn:0<n):
    (paramInitialTreeZero Q hn).P.S=Q.zeroExpr.denotation:=by
  unfold paramInitialTreeZero
  rw [ParamChainTerminal.widen_domain (Q.initialZero hn) (paramInitialTreeDegree_left m n D)]
  rfl

theorem paramInitialTreeZero_first {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotData m n D S f)(hn:0<n):
    (paramInitialTreeZero Q hn).P.X 0=(Q.initialZero hn).P.X 0:=by
  unfold paramInitialTreeZero
  exact ParamChainTerminal.widen_first (Q.initialZero hn) (paramInitialTreeDegree_left m n D)

theorem paramInitialTreeZero_weight {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    (Q:ParamPivotData m n D S f)(hn:0<n):
    (paramInitialTreeZero Q hn).P.K=1:=by
  unfold paramInitialTreeZero
  rw [ParamChainTerminal.widen_weight (Q.initialZero hn) (paramInitialTreeDegree_left m n D)]
  rfl

theorem paramInitialRecipe_domain {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {Q:ParamPivotData m n D S f}{i:Fin n}{σ:Bool}(R:ParamNormalizedRecipe Q i σ):
    R.initial.S=(Q.branchExpr i σ).denotation:=rfl

theorem paramInitialRecipe_weight {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {Q:ParamPivotData m n D S f}{i:Fin n}{σ:Bool}(R:ParamNormalizedRecipe Q i σ):
    R.initial.K=1:=rfl

end
end R604
