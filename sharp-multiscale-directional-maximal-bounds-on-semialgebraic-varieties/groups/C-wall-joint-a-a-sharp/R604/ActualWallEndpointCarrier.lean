module
public import R604.ActualFiniteFiberDimension
public import R604.ActualWallEndpointFormula

@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem wallPrefix_tuple {m n:ℕ}(y:Ambient m)(v:Fin n→ℝ):
    wallPrefix (cadTuplePoint y v)=y:=by
  ext i
  exact cadTuplePoint_base y v i

theorem wallEndpointFormula_finite {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D)
    (y:Ambient m):Set.Finite {z∈(wallEndpointFormula A hS hD).denotation|wallPrefix z=y}:=by
  let T:={t:ℝ|A.holds (concatAmbient y (scalarPoint t))}
  have hF: (wallIntervalPairs T).Finite:=actual_wall_parameter_intervals_finite A y
  apply (hF.image (concatAmbient y)).subset
  intro z hz
  obtain ⟨y',v,hV⟩:=cadTuplePoint_surj (n:=m) (k:=2) z
  have he:y'=y:=by have H:=hz.2;rw [←hV,wallPrefix_tuple] at H;exact H
  subst y'
  let w:Ambient 2:=WithLp.toLp 2 v
  have hv:w∈wallIntervalPairs T:=by
    have H:v=![v 0,v 1]:=by funext i;fin_cases i <;> rfl
    have hh:=(wallEndpointFormula_exact A hS hD y (v 0) (v 1)).mp (by
      rw [←H,hV];exact hz.1)
    exact hh
  exact ⟨w,hv,hV⟩

theorem wallEndpointFormula_dimension {m D:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D):
    realDimensionLE (wallEndpointFormula A hS hD).denotation m:=by
  apply realDimensionLE_of_dimH_le
  exact actual_semialgebraic_finite_fiber_dimH
    ⟨wallEndpointFormula A hS hD,(wallEndpointFormula_bound A hS hD).1,(wallEndpointFormula_bound A hS hD).2,rfl⟩
    (wallEndpointFormula_finite A hS hD)

/-- The comparison label space consists of the actual finite endpoint
pairs, not an artificial additional independent coordinate. Attaching
the exact joint endpoint vector graph yields dimension at most m. -/
theorem actual_wall_endpoint_groupCarrier {m n d D B:ℕ}(A:SAExpr (m+1))(hS:A.size≤D)(hD:A.degree≤D)
    (W:Ambient (m+2)→Fin d→Ambient n)
    (hW:SemialgebraicComplexity B (groupGraphPoint W '' (wallEndpointFormula A hS hD).denotation)):
    GroupCarrier (B+(wallEndpointBudgetPoly m).eval D) m (wallEndpointFormula A hS hD).denotation W:=by
  refine ⟨?_,?_,wallEndpointFormula_dimension A hS hD⟩
  · exact ⟨wallEndpointFormula A hS hD,(wallEndpointFormula_bound A hS hD).1.trans (Nat.le_add_left _ _),
      (wallEndpointFormula_bound A hS hD).2.trans (Nat.le_add_left _ _),rfl⟩
  · obtain ⟨b,hbS,hbD,hb⟩:=hW
    exact ⟨b,hbS.trans (Nat.le_add_right _ _),hbD.trans (Nat.le_add_right _ _),hb⟩

end
end R604
