module
public import R604.ActualMarkerInfimumFormula

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def cadMarkerPairComparison {m:ℕ}(equality:Bool):SAExpr (m+2):=
  if equality then .eqZero (cadTupleVar 1-cadTupleVar 0) else cutTupleGT 0 1

theorem cadMarkerPairComparison_exact {m:ℕ}(equality:Bool)(y:Ambient m)(u v:ℝ):
    (cadMarkerPairComparison equality).holds (cadTuplePoint y ![u,v])↔(if equality then u=v else u<v):=by
  cases equality
  · exact cutTupleGT_exact y ![u,v] 0 1
  · change saEval (cadTupleVar 1-cadTupleVar 0) (cadTuplePoint y ![u,v])=0↔u=v
    have hEq:saEval (cadTupleVar 1-cadTupleVar 0) (cadTuplePoint y ![u,v])=
      saEval (cadTupleVar 1) (cadTuplePoint y ![u,v])-saEval (cadTupleVar 0) (cadTuplePoint y ![u,v]):=by simp [saEval]
    rw [hEq,cadTupleVar_eval,cadTupleVar_eval]
    change v-u=0↔u=v
    rw [sub_eq_zero,eq_comm]

theorem cadMarkerPairComparison_bound {m:ℕ}(equality:Bool):
    (cadMarkerPairComparison (m:=m) equality).size≤1∧(cadMarkerPairComparison (m:=m) equality).degree≤1:=by
  cases equality
  · exact cutTupleGT_bound 0 1
  · exact ⟨le_rfl,(MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))⟩

def cadMarkerPairRaw {m:ℕ}(G H:SAExpr (m+1))(eq:Bool):SAExpr (m+2):=
  .conj (G.subst (cadTupleSelect ![0])) (.conj (H.subst (cadTupleSelect ![1])) (cadMarkerPairComparison eq))

theorem cadMarkerPairRaw_exact {m:ℕ}(G H:SAExpr (m+1))(eq:Bool)(y:Ambient m)(u v:ℝ):
    (cadMarkerPairRaw G H eq).holds (cadTuplePoint y ![u,v])↔
      G.holds (concatAmbient y (scalarPoint u))∧H.holds (concatAmbient y (scalarPoint v))∧
      (if eq then u=v else u<v):=by
  simp only [cadMarkerPairRaw,SAExpr.holds,cadTupleSelectExpr_exact,cadMarkerPairComparison_exact]
  have h1:(![u,v]:Fin 2→ℝ)∘(![0]:Fin 1→Fin 2)=![u]:=by funext i;fin_cases i;rfl
  have h2:(![u,v]:Fin 2→ℝ)∘(![1]:Fin 1→Fin 2)=![v]:=by funext i;fin_cases i;rfl
  rw [h1,h2]
  have h3:∀w:ℝ,cadTuplePoint y ![w]=concatAmbient y (scalarPoint w):=by
    intro w;unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  rw [h3,h3]

theorem cadMarkerPairRaw_bound {m D:ℕ}(G H:SAExpr (m+1))(eq:Bool)
    (hGS:G.size≤D)(hGD:G.degree≤D)(hHS:H.size≤D)(hHD:H.degree≤D):
    (cadMarkerPairRaw G H eq).size≤2*D+3∧(cadMarkerPairRaw G H eq).degree≤2*D+3:=by
  have h1: (G.subst (cadTupleSelect (k:=2) ![0])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=2) ![0]) _).trans (by simpa using hGD)
  have h2: (H.subst (cadTupleSelect (k:=2) ![1])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=2) ![1]) _).trans (by simpa using hHD)
  have h3:=cadMarkerPairComparison_bound (m:=m) eq
  unfold cadMarkerPairRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  exact ⟨by omega,max_le (h1.trans (by omega)) (max_le (h2.trans (by omega)) (h3.2.trans (by omega)))⟩

/-- Exact two-graph height comparison over the common column parameter.
No dependence on the number of sample frequencies or columns. -/
theorem actual_marker_pair_predicate {m D:ℕ}{α:Type*}(y:α→Ambient m)(a b:α→ℝ)
    (G H:SAExpr (m+1))(eq:Bool)
    (hGS:G.size≤D)(hGD:G.degree≤D)(hHS:H.size≤D)(hHD:H.degree≤D)
    (hG:∀z u,G.holds (concatAmbient (y z) (scalarPoint u))↔u=a z)
    (hH:∀z u,H.holds (concatAmbient (y z) (scalarPoint u))↔u=b z):
    ∃A:SAExpr m,A.size≤cadExistBlockBudget m 2 (2*D+3)∧A.degree≤cadExistBlockBudget m 2 (2*D+3)∧
      ∀z:α,A.holds (y z)↔(if eq then a z=b z else a z<b z):=by
  have hBounds:=cadMarkerPairRaw_bound G H eq hGS hGD hHS hHD
  obtain ⟨A,hAS,hAD,hA⟩:=actual_cad_quantitative_block_existential (n:=m) (m:=2)
    (cadMarkerPairRaw G H eq) hBounds.1 hBounds.2
  refine ⟨A,hAS,hAD,fun z=>?_⟩
  rw [hA]
  have hTuple:∀w:Ambient 2,concatAmbient (y z) w=cadTuplePoint (y z) ![w 0,w 1]:=by
    intro w;unfold cadTuplePoint;congr 1;ext i;fin_cases i <;> rfl
  simp_rw [hTuple,cadMarkerPairRaw_exact,hG,hH]
  constructor
  · rintro ⟨w,h1,h2,h3⟩
    rwa [h1,h2] at h3
  · intro h
    exact ⟨scalarGraphPoint (a z) (b z),rfl,rfl,h⟩

end
end R604
