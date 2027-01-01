module
public import R604.ActualWallChartPullback
public import R604.ActualWallFiberComponent
public import R604.ActualWallEndpointChainGroups

@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section

/-- Original Section 9 prepared graph. The finite roster is exactly
the nonzero normalized derivative columns of the actual chains.
The graph's independent/free coordinates are y,t; the actual
polynomial wall remains in original graph coordinates. The
dependent data are the analytic chart and actual polynomial
descriptions, not hypotheses about operator energies or dimension
of the comparison vectors. -/
structure WallPreparedGraphData (m a n s q D:ℕ) where
  S:Set (Ambient a)
  hS:SemialgebraicComplexity D S
  e:Fin (m+1)↪Fin a
  U:Set (Ambient (m+1))
  hUOpen:IsOpen U
  hUNonempty:U.Nonempty
  J:Ambient (m+1)→Ambient a
  hJRange:J '' U=S
  hJInverse:∀z∈U,coordinateProjection e (J z)=z
  hJAnalytic:∀z∈U,∀j,AnalyticAt ℝ (fun y=>J y j) z
  Y:Set (Ambient m)
  l:Ambient m→ℝ
  r:Ambient m→ℝ
  hLR:∀y,l y<r y
  hU:∀y t,concatAmbient y (scalarPoint t)∈U↔y∈Y∧t∈Ioo (l y) (r y)
  C:∀y,Fin s→FiberChainData n (l y) (r y)
  b:Fin s→ℕ
  hb:∀y i,(C y i).b=b i
  hq:∀i,b i<q
  B:Fin s→Fin q→SAExpr ((m+1)+n)
  hBS:∀i j,(B i j).size≤D
  hBD:∀i j,(B i j).degree≤D
  hB:∀y∈Y,∀i j t w,(B i j).holds (concatAmbient (concatAmbient y (scalarPoint t)) w)↔
      t∈Ioo (l y) (r y)∧w=chainExtended (C y i) j.val t
  d:ℕ
  col:Fin d≃(Σ i:Fin s,Fin (b i+1))
  X:Fin d→Ambient a→Ambient n
  hX:∀y∈Y,∀t∈Ioo (l y) (r y),∀j,
    X j (J (concatAmbient y (scalarPoint t)))=chainExtended (C y (col j).1) (col j).2.val t
  hXNonzero:∀i,∀z∈S,X i z≠0
  G:Fin d→SAExpr (a+n)
  hGS:∀i,(G i).size≤D
  hGD:∀i,(G i).degree≤D
  hG:∀i z v,(G i).holds (concatAmbient z v)↔z∈S∧v=X i z

def WallPreparedGraphData.chart {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D):
    CADFreeChart P.S:=⟨m+1,P.e,P.U,P.hUOpen,P.hUNonempty,P.J,P.hJRange,P.hJInverse,P.hJAnalytic⟩

def WallPreparedGraphData.graphPoint {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (y:Ambient m)(t:ℝ):Ambient a:=P.J (concatAmbient y (scalarPoint t))

theorem WallPreparedGraphData.graphPoint_mem {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    {y:Ambient m}{t:ℝ}(hy:y∈P.Y)(ht:t∈Ioo (P.l y) (P.r y)):
    P.graphPoint y t∈P.S:=
  P.chart.mapsTo ((P.hU y t).2 ⟨hy,ht⟩)

theorem WallPreparedGraphData.graphPoint_continuousOn {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D){y:Ambient m}(hy:y∈P.Y):
    ContinuousOn (P.graphPoint y) (Ioo (P.l y) (P.r y)):=by
  exact P.chart.continuousOn.comp
    (continuous_concatAmbient_scalar (y:=fun _:ℝ=>y) (t:=id) continuous_const continuous_id).continuousOn
    (fun t ht=>(P.hU y t).2 ⟨hy,ht⟩)

end
end R604
