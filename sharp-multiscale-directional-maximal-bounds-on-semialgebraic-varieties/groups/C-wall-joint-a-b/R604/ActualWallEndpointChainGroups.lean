module
public import R604.ActualWallEndpointComparisonGraph
public import R604.ActualCurveComparisonData

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Fixed ordering of all alternatives exactly as in the finite
smooth endpoint expansion. It uses the same endpoint choice as
the comparison multiplier, including padded zero columns. -/
def wallCurveEndpointSide (s q:ℕ)(i:Fin (curveFlatCount s q)):Bool:=
  let p:=curveFlatEquiv s q i
  curvePatternEquiv s q p.1 p.2.1 p.2.2

theorem wallCurveEndpointSide_exact {s q:ℕ}(i:Fin (curveFlatCount s q))(a c:ℝ):
    curveEndpointPattern s q a c (curveFlatEquiv s q i).1
      (curveFlatEquiv s q i).2.1 (curveFlatEquiv s q i).2.2.val=
    if wallCurveEndpointSide s q i then c else a:=by
  simp [wallCurveEndpointSide,curveEndpointPattern,(curveFlatEquiv s q i).2.2.isLt]
  rfl

/-- The exact endpoint rows entering the operator identity come from
one genuine semialgebraic graph of dimension at most m. The real
fiber chain is fixed by y, with semialgebraic graph of every column
on its full original interval. No estimate for a comparison operator
or bound on the number of sampled labels is assumed. -/
theorem actual_wall_endpoint_chain_groups {m n s q D E:ℕ}
    (A:SAExpr (m+1))(hAS:A.size≤D)(hAD:A.degree≤D)
    (Y:Set (Ambient m))(L R:Ambient m→ℝ)
    (C:∀y:Ambient m,Fin s→FiberChainData n (L y) (R y))
    (hLR:∀y∈Y,L y<R y)
    (B:Fin s→Fin q→SAExpr ((m+1)+n))
    (hBS:∀i j,(B i j).size≤E)(hBD:∀i j,(B i j).degree≤E)
    (hB:∀y∈Y,∀i j t w,(B i j).holds (concatAmbient (concatAmbient y (scalarPoint t)) w)↔
      t∈Ioo (L y) (R y)∧w=chainExtended (C y i) j.val t)
    (hI:∀y a c,maximalWallInterval {t|A.holds (concatAmbient y (scalarPoint t))} a c→
      y∈Y∧L y≤a∧c≤R y):
    ∃W:Ambient (m+2)→Fin (curveFlatCount s q)→Ambient n,
      GroupCarrier ((wallEndpointBudgetPoly m).eval D+
        (1+curveFlatCount s q*((wallFiberClosureBudgetPoly m n).eval E+1))+
        (wallEndpointBudgetPoly m).eval D+2) m
        (wallEndpointFormula A hAS hAD).denotation W∧
      ∀y:Ambient m,∀a c:ℝ,W (cadTuplePoint y ![a,c])=curveComparisonVectors (m:=q) (C y) a c:=by
  let X:=fun (i:Fin (curveFlatCount s q)) (y:Ambient m) (t:ℝ)=>
    chainExtended (C y (curveFlatEquiv s q i).2.1) (curveFlatEquiv s q i).2.2.val t
  let P:=fun (i:Fin (curveFlatCount s q))=>
    B (curveFlatEquiv s q i).2.1 (curveFlatEquiv s q i).2.2
  obtain ⟨W,hW,hEq⟩:=actual_wall_endpoint_comparison_graph A hAS hAD L R X P
    (fun i=>hBS _ _) (fun i=>hBD _ _) (wallCurveEndpointSide s q)
    (by
      intro y a c h
      obtain ⟨hy,ha,hc⟩:=hI y a c h
      refine ⟨hLR y hy,ha,hc,?_⟩
      intro i
      exact ⟨chainExtended_continuous _ (hLR y hy) _,hB y hy _ _⟩)
  refine ⟨W,hW,?_⟩
  intro y a c
  funext i
  rw [hEq]
  change chainExtended _ _ (if wallCurveEndpointSide s q i then c else a)=_
  change _=chainExtended (C y (curveFlatEquiv s q i).2.1) (curveFlatEquiv s q i).2.2.val _
  rw [←wallCurveEndpointSide_exact i a c]

end
end R604
