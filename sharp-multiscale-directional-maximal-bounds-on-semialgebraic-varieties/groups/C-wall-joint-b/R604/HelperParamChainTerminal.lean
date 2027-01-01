module
public import R604.HelperParamChainExtend

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def ParamChainPrefix.widen {m n b D E:ℕ}(P:ParamChainPrefix m n b D)(h:E≥D):ParamChainPrefix m n b E where
  S:=P.S;X:=P.X;w:=P.w;pivot:=P.pivot;sign:=P.sign;A:=P.A;W:=P.W
  hAS:=fun j hj i=>(P.hAS j hj i).trans h
  hAD:=fun j hj i=>(P.hAD j hj i).trans h
  hA:=P.hA
  hWS:=fun j hj=>(P.hWS j hj).trans h
  hWD:=fun j hj=>(P.hWD j hj).trans h
  hW:=P.hW
  hOpen:=P.hOpen
  hAnalytic:=P.hAnalytic
  hWeightAnalytic:=P.hWeightAnalytic
  sign_unit:=P.sign_unit
  pivot_value:=P.pivot_value
  coordinate_bound:=P.coordinate_bound
  weight_pos:=P.weight_pos
  deriv_eq:=P.deriv_eq
  K:=P.K
  hK:=P.hK
  hRel:=P.hRel

structure ParamChainTerminal (m n D:ℕ) where
  b:ℕ
  P:ParamChainPrefix m n b D
  last_constant:∀y a c,Ioo a c⊆paramFiber P.S y→∃V:Ambient n,∀t∈Ioo a c,P.vector b y t=V

def ParamChainTerminal.widen {m n D E:ℕ}(T:ParamChainTerminal m n D)(h:D≤E):ParamChainTerminal m n E where
  b:=T.b
  P:=T.P.widen h
  last_constant:=T.last_constant

def ParamChainTerminal.chain {m n D:ℕ}(P:ParamChainTerminal m n D)(y:Ambient m){a c:ℝ}
    (hI:Ioo a c⊆paramFiber P.P.S y):FiberChainData n a c:=
  (P.P.atInterval y hI).finish (P.last_constant y a c hI)

def paramTerminalBudget (m n D:ℕ):ℕ:=D+paramZeroBranchBudget m n (paramDerivativeBudget m D)+1

def ParamChainPrefix.zeroTerminal {m n b D:ℕ}(P:ParamChainPrefix m n b D)
    (Q:ParamPivotData m n (paramDerivativeBudget m D) P.S P.lastDerivative):
    ParamChainTerminal m n (paramTerminalBudget m n D) where
  b:=b
  P:=P.restrict Q.zeroExpr Q.zeroExpr_bound.1 Q.zeroExpr_bound.2 Q.zeroExpr_subset Q.zeroExpr_open
  last_constant:=fun y a c hI=>P.zero_terminal Q y hI

theorem ParamChainPrefix.empty_of_depth {m n b D:ℕ}(P:ParamChainPrefix m n b D)(hb:n≤b):P.S=∅:=by
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro x hx
  obtain ⟨y,v,rfl⟩:=cadTuplePoint_surj (n:=m) (k:=1) x
  have hv:v=![v 0]:=by funext j;fin_cases j;rfl
  rw [hv] at hx
  have ht:v 0∈paramFiber P.S y:=hx
  obtain ⟨ε,hε,hBall⟩:=Metric.isOpen_iff.mp (P.hOpen y) (v 0) ht
  have hI:Ioo (v 0-ε) (v 0+ε)⊆paramFiber P.S y:=by
    intro u hu
    exact hBall (by rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith [hu.1,hu.2])
  have h:=P.depth_bound y (show v 0-ε<v 0+ε by linarith) hI
  omega

end
end R604
