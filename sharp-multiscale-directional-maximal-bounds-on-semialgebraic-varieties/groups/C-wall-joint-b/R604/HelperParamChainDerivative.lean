module
public import R604.HelperParamChainPrefix

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def paramDerivativeBudget (m D:ℕ):ℕ:=cadQEBudget (m+2) (cadDerivativeBudget m D)

def ParamChainPrefix.lastDerivative {m n b D:ℕ}(P:ParamChainPrefix m n b D)(i:Fin n):
    Ambient (m+1)→ℝ:=paramFiberDeriv (P.X b i)

theorem actual_param_derivative_pivot_data {m n b D:ℕ}(hn:0<n)(P:ParamChainPrefix m n b D):
    Nonempty (ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative):=by
  choose A hAS hAD hA using fun i:Fin n=>actual_param_fiber_derivative_formula (P.A b i)
    (P.hAS b le_rfl i) (P.hAD b le_rfl i) (P.hA b le_rfl i) P.hOpen
    (fun y t ht=>(P.hAnalytic b le_rfl i y t ht).differentiableAt)
  obtain ⟨Q⟩:=actual_param_pivot_queries hn P.lastDerivative A hAS hAD hA
  exact ⟨⟨A,hAS,hAD,hA,Q⟩⟩

theorem ParamChainPrefix.lastDerivative_at {m n b D:ℕ}(P:ParamChainPrefix m n b D)(i:Fin n)
    (y:Ambient m)(t:ℝ)(ht:t∈paramFiber P.S y):
    HasDerivAt (paramFiberFun (P.X b i) y) (P.lastDerivative i (cadTuplePoint y ![t])) t:=by
  rw [ParamChainPrefix.lastDerivative,paramFiberDeriv_at]
  exact (P.hAnalytic b le_rfl i y t ht).differentiableAt.hasDerivAt

theorem ParamChainPrefix.zero_terminal {m n b D:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative)
    (y:Ambient m){a c:ℝ}(hI:Ioo a c⊆paramFiber Q.zeroExpr.denotation y):
    ∃V:Ambient n,∀t∈Ioo a c,P.vector b y t=V:=by
  apply actual_curve_zero_derivative_constant
  intro t ht
  have hs:=((Q.zeroExpr_exact y t).mp (hI ht)).2
  have H:=curveCoordVector_hasDerivAt (f:=fun i=>paramFiberFun (P.X b i) y) (f':=fun i t=>P.lastDerivative i (cadTuplePoint y ![t])) (t:=t) (fun i=>P.lastDerivative_at i y t hs.1)
  have hZ:curveCoordVector (fun i=>fun t=>P.lastDerivative i (cadTuplePoint y ![t])) t=0:=by
    ext i
    exact hs.2 i
  rw [hZ] at H
  exact H

theorem ParamNormalizedRecipe.weight_rel_on_branch {m n D:ℕ}{S:Set (Ambient (m+1))}{f:Fin n→Ambient (m+1)→ℝ}
    {P:ParamPivotData m n D S f}{i:Fin n}{b:Bool}(R:ParamNormalizedRecipe P i b)
    (y:Ambient m){a c:ℝ}(hac:a<c)(hI:Ioo a c⊆paramFiber (P.branchExpr i b).denotation y):
    ∀t∈Ioo a c,|deriv (paramFiberFun (paramWeight f i b) y) t/paramWeight f i b (cadTuplePoint y ![t])|
      ≤scalarLogderConstant (D+1)/markerDistance a c t:=by
  have hs:Ioo a c⊆paramFiber S y:=fun t ht=>(P.branch_subset i b) (hI ht)
  have hNo:∀t∈Ioo a c,t∉P.cut.cuts y:=fun t ht=>((P.branchExpr_exact i b y t).mp (hI ht)).1
  have hPrep:=P.prepared y hac hs hNo i
  intro t ht
  have hw:= (R.actual_values y t (hI ht)).1
  have hσ:paramPivotSign b≠0:=fun h=>by have H:=paramPivotSign_abs b;rw [h,abs_zero] at H;norm_num at H
  have hNZ:f i (cadTuplePoint y ![t])≠0:=by
    intro hz
    unfold paramWeight at hw
    rw [hz,mul_zero] at hw
    exact lt_irrefl _ hw
  have hDer:=((hPrep.1 t ht).differentiableAt.hasDerivAt).const_mul (paramPivotSign b)
  have hEq:deriv (paramFiberFun (paramWeight f i b) y) t=
      paramPivotSign b*deriv (paramFiberFun (f i) y) t:=hDer.deriv
  rw [hEq,paramWeight]
  have he:(paramPivotSign b*deriv (paramFiberFun (f i) y) t)/(paramPivotSign b*f i (cadTuplePoint y ![t]))=
        deriv (paramFiberFun (f i) y) t/f i (cadTuplePoint y ![t]):=by field_simp [hσ,hNZ]
  rw [he]
  rcases hPrep.2 with H|H
  · exact (hNZ (H t ht)).elim
  · exact H.2 t ht

end
end R604
