module
public import R604.HelperParamNormalize
public import R604.HelperParamZeroBranch
public import R604.ActualCurveChainPrefix

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

/-- Actual prefix of normalized derivative columns on one uniformly
described open-fiber domain. All graphs describe the SAME domain. -/
structure ParamChainPrefix (m n b D:ℕ) where
  S:Set (Ambient (m+1))
  X:ℕ→Fin n→Ambient (m+1)→ℝ
  w:ℕ→Ambient (m+1)→ℝ
  pivot:ℕ→Fin n
  sign:ℕ→ℝ
  A:ℕ→Fin n→SAExpr (m+2)
  W:ℕ→SAExpr (m+2)
  hAS:∀j≤b,∀i,(A j i).size≤D
  hAD:∀j≤b,∀i,(A j i).degree≤D
  hA:∀j≤b,∀i,ParamScalarFormula S (X j i) (A j i)
  hWS:∀j<b,(W j).size≤D
  hWD:∀j<b,(W j).degree≤D
  hW:∀j<b,ParamScalarFormula S (w j) (W j)
  hOpen:∀y,IsOpen (paramFiber S y)
  hAnalytic:∀j≤b,∀i y t,t∈paramFiber S y→AnalyticAt ℝ (paramFiberFun (X j i) y) t
  hWeightAnalytic:∀j<b,∀y t,t∈paramFiber S y→AnalyticAt ℝ (paramFiberFun (w j) y) t
  sign_unit:∀j≤b,|sign j|=1
  pivot_value:∀j≤b,∀x∈S,X j (pivot j) x=sign j
  coordinate_bound:∀j≤b,∀x∈S,∀i,|X j i x|≤1
  weight_pos:∀j<b,∀x∈S,0<w j x
  deriv_eq:∀j<b,∀y t,t∈paramFiber S y→∀i,
    HasDerivAt (paramFiberFun (X j i) y) (w j (cadTuplePoint y ![t])*X (j+1) i (cadTuplePoint y ![t])) t
  K:ℝ
  hK:1≤K
  hRel:∀j<b,∀(y:Ambient m)(a c:ℝ),a<c→Ioo a c⊆paramFiber S y→∀t∈Ioo a c,
    |deriv (paramFiberFun (w j) y) t/w j (cadTuplePoint y ![t])|≤K/markerDistance a c t

def ParamChainPrefix.vector {m n b D:ℕ}(P:ParamChainPrefix m n b D)(j:ℕ)(y:Ambient m):ℝ→Ambient n:=
  curveCoordVector (fun i=>paramFiberFun (P.X j i) y)

def ParamChainPrefix.atInterval {m n b D:ℕ}(P:ParamChainPrefix m n b D)(y:Ambient m){a c:ℝ}
    (hI:Ioo a c⊆paramFiber P.S y):CurveChainPrefix n a c where
  b:=b
  X:=fun j=>P.vector j y
  w:=fun j=>paramFiberFun (P.w j) y
  pivot:=P.pivot
  sign:=P.sign
  sign_unit:=P.sign_unit
  pivot_value:=fun j hj t ht=>P.pivot_value j hj _ (hI ht)
  coordinate_bound:=fun j hj t ht i=>P.coordinate_bound j hj _ (hI ht) i
  weight_pos:=fun j hj t ht=>P.weight_pos j hj _ (hI ht)
  weight_cont:=fun j hj t ht=>(P.hWeightAnalytic j hj y t (hI ht)).continuousAt.continuousWithinAt
  deriv_eq:=by
    intro j hj t ht
    have H:=curveCoordVector_hasDerivAt (f:=fun i=>paramFiberFun (P.X j i) y)
      (f':=fun i u=>P.w j (cadTuplePoint y ![u])*P.X (j+1) i (cadTuplePoint y ![u])) (t:=t)
      (fun i=>P.deriv_eq j hj y t (hI ht) i)
    convert H using 1 <;> ext i <;> rfl

theorem ParamChainPrefix.depth_bound {m n b D:ℕ}(P:ParamChainPrefix m n b D)(y:Ambient m){a c:ℝ}
    (hac:a<c)(hI:Ioo a c⊆paramFiber P.S y):b<n:=
  (P.atInterval y hI).length_lt_dim hac

/-- The relative derivative at every later subinterval is retained
literally, not recomputed from point samples. -/
theorem ParamChainPrefix.interval_relative {m n b D:ℕ}(P:ParamChainPrefix m n b D)(y:Ambient m){a c:ℝ}
    (hac:a<c)(hI:Ioo a c⊆paramFiber P.S y):
    ∀j<b,∀u∈Ioo a c,|deriv ((P.atInterval y hI).w j) u/(P.atInterval y hI).w j u|≤P.K/markerDistance a c u:=
  fun j hj u hu=>P.hRel j hj y a c hac hI u hu

end
end R604
