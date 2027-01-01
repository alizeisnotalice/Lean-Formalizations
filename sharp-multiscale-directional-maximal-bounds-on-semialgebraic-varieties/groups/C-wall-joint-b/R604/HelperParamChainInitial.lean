module
public import R604.HelperParamChainPrefix

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def ParamNormalizedRecipe.initial {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {P:ParamPivotData m n D S f}{i:Fin n}{b:Bool}(R:ParamNormalizedRecipe P i b):
    ParamChainPrefix m n 0 (paramNormalizeBudget m n D) where
  S:=(P.branchExpr i b).denotation
  X:=fun _=>paramNormalized f i b
  w:=fun _ _=>0
  pivot:=fun _=>i
  sign:=fun _=>paramPivotSign b
  A:=fun _=>R.A
  W:=fun _=>.eqZero 0
  hAS:=fun _ _=>R.hAS
  hAD:=fun _ _=>R.hAD
  hA:=fun _ _=>R.hA
  hWS:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  hWD:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  hW:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  hOpen:=P.branch_open i b
  hAnalytic:=fun _ _ j y t ht=>(R.actual_analytic y t ht).1 j
  hWeightAnalytic:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  sign_unit:=fun _ _=>paramPivotSign_abs b
  pivot_value:=by
    intro j hj x hx
    obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
    have hv:v=![v 0]:=by funext j;fin_cases j;rfl
    rw [hv] at hx ⊢
    exact (R.actual_values y (v 0) hx).2.1
  coordinate_bound:=by
    intro j hj x hx k
    obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
    have hv:v=![v 0]:=by funext j;fin_cases j;rfl
    rw [hv] at hx ⊢
    exact (R.actual_values y (v 0) hx).2.2.1 k
  weight_pos:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  deriv_eq:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)
  K:=1
  hK:=le_rfl
  hRel:=fun _ hj=>False.elim (Nat.not_lt_zero _ hj)

theorem ParamNormalizedRecipe.initial_original {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {P:ParamPivotData m n D S f}{i:Fin n}{b:Bool}(R:ParamNormalizedRecipe P i b)
    (y:Ambient m)(t:ℝ)(ht:t∈paramFiber (R.initial).S y):
    curveCoordVector (fun j=>paramFiberFun (f j) y) t=
      (paramWeight f i b (cadTuplePoint y ![t])) • R.initial.vector 0 y t:=
  (R.actual_values y t ht).2.2.2

end
end R604
