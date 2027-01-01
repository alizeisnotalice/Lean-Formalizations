module
public import R604.ActualChartWallPreparation
public import R604.ActualWallEndpointGeometry

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical Topology
noncomputable section

/-- True polynomial wall in the original graph pulls back to the
open free-coordinate domain by exact fixed-variable elimination.
The mixed degree bound for projections is applied on the original
coordinates, so this chart pullback does not increase the L exponent
in the projection-energy estimate. -/
theorem actual_wall_chart_pullback {k D L:ℕ}{S:Set (Ambient k)}
    (hS:SemialgebraicComplexity D S)(B:CADFreeChart S)
    (Q:MvPolynomial (Fin k) ℝ)(hQ:Q.totalDegree≤L):
    ∃A:SAExpr B.m,A.size≤cadExistBlockBudget B.m k (D+L+3+2*B.m+2)∧
      A.degree≤cadExistBlockBudget B.m k (D+L+3+2*B.m+2)∧
      A.denotation={y∈B.U|saEval Q (B.f y)≠0}:=by
  obtain ⟨A,hAS,hAD,hA⟩:=hS
  let T:SAExpr k:=.conj A (.neg (.eqZero Q))
  have hTS:T.size≤D+L+3:=by simp only [T,SAExpr.size];omega
  have hTD:T.degree≤D+L+3:=by simp only [T,SAExpr.degree];exact max_le (by omega) (by omega)
  have hT:T.denotation={x∈S|saEval Q x≠0}:=by
    ext x
    have hAx:A.holds x↔x∈S:=by rw [←hA];rfl
    change A.holds x∧¬saEval Q x=0↔_
    rw [hAx];rfl
  obtain ⟨E,hES,hED,hE⟩:=actual_cad_coordinate_quantitative_qe T hTS hTD B.e
  refine ⟨E,hES,hED,?_⟩
  rw [hE,hT,←B.wall_projection_image Q,Set.image_image]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change coordinateProjection B.e (B.f x)∈_
    rw [B.inverse_coordinates x hx.1]
    exact hx
  · intro hy
    exact ⟨y,hy,B.inverse_coordinates y hy.1⟩

end
end R604
