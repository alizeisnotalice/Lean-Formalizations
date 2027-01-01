module
public import R604.ActualWallFiberClosureExact
public import R604.ActualMarkerNearVectorGraph
public import R604.ActualSamplingPreparedCell
public import R604.ActualQuantitativeFiniteVectorGraphs
public import R604.ActualMarkerFarVectorGraph

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem signMarkerTuple_one {m:ℕ}(y:Ambient m)(e:ℝ):cadTuplePoint y ![e]=concatAmbient y (scalarPoint e):=by
  unfold cadTuplePoint
  congr 1
  ext i
  fin_cases i
  rfl

def closedSignMarkerBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadVectorGraphBudgetPoly m n).comp
    ((cadQEBudgetPoly (m+n)).comp (Polynomial.X+wallFiberClosureBudgetPoly m n+1))

/-- Actual sign marker graph at the same chosen endpoint, including
prepared boundary endpoints. At any actual base label this closure
fiber is singleton. Exceptional base points need no false global
uniqueness: the finite-vector graph roster selects the true value. -/
theorem actual_closed_sign_marker_graphs {m n s D:ℕ}{α:Type*}
    (P:SamplingPreparedCell m n s D α)(i:Fin s)(B:SAExpr (m+1))
    (hB:lastCoordinateGraph B.denotation)(hBS:B.size≤D)(hBD:B.degree≤D):
    ∃L:Finset (SAExpr (m+n)),L.card≤(closedSignMarkerBudgetPoly m n).eval D∧
      (∀G∈L,cadVectorFiberGraph (n:=m) (m:=n) G∧G.size≤(closedSignMarkerBudgetPoly m n).eval D∧
        G.degree≤(closedSignMarkerBudgetPoly m n).eval D)∧
      ∀z e,e∈Icc (P.a z) (P.c z)→B.holds (concatAmbient (P.y z) (scalarPoint e))→
        ∃G∈L,G.holds (concatAmbient (P.y z) (chainExtended (P.D z i) 0 e)):=by
  obtain ⟨C,hCS,hCD,hC⟩:=actual_wall_fiber_closure_qe (P.A i 0) (P.hAS i 0) (P.hAD i 0)
  let M:ℕ:=D+(wallFiberClosureBudgetPoly m n).eval D+1
  let F:=cadNearVectorGraphFormula B C
  let U:Fin (m+1)→MvPolynomial (Fin ((m+n)+1)) ℝ:=Fin.lastCases (MvPolynomial.X (Fin.last (m+n)))
    (fun i=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
  have hU:∀i,(U i).totalDegree≤1:=by intro i;induction i using Fin.lastCases <;> simp [U]
  have hV:=cadColumnSubst_degree (L:=1) (fun i:Fin m=>MvPolynomial.X (Fin.castAdd 1 (Fin.castAdd n i)))
    (MvPolynomial.X (Fin.last (m+n))) (fun i:Fin n=>MvPolynomial.X (Fin.castAdd 1 (Fin.natAdd m i)))
    (by intro i;simp) (by simp) (by intro i;simp)
  have hFS:F.size≤M:=by unfold F cadNearVectorGraphFormula M;simp only [SAExpr.size,SAExpr.subst_size];omega
  have hFD:F.degree≤M:=by
    unfold F cadNearVectorGraphFormula
    simp only [SAExpr.degree,max_le_iff]
    have H1:=SAExpr.subst_degree _ hU B
    have H2:=SAExpr.subst_degree _ hV C
    simp only [Nat.mul_one] at H1 H2
    exact ⟨H1.trans (hBD.trans (by unfold M;omega)),H2.trans (hCD.trans (by unfold M;omega))⟩
  obtain ⟨G,hGS,hGD,hG⟩:=actual_cad_quantitative_existential F hFS hFD
  have hGexact:∀y:Ambient m,∀v:Ambient n,G.holds (concatAmbient y v)↔
      ∃e:ℝ,B.holds (concatAmbient y (scalarPoint e))∧C.holds (concatAmbient (cadTuplePoint y ![e]) v):=by
    intro y v
    rw [hG]
    simp only [F,cadNearVectorGraphFormula_exact]
  obtain ⟨L,hL,hProp,hCov⟩:=actual_quantitative_finite_vector_graphs m n (cadQEBudget (m+n) M) G hGS hGD
  have hBound:(closedSignMarkerBudgetPoly m n).eval D=(cadVectorGraphBudgetPoly m n).eval (cadQEBudget (m+n) M):=by
    simp [closedSignMarkerBudgetPoly,Polynomial.eval_comp,cadQEBudgetPoly_eval,M]
  refine ⟨L,by rwa [hBound],fun A hA=>⟨(hProp A hA).1,by rw [hBound];exact (hProp A hA).2.2.1,by rw [hBound];exact (hProp A hA).2.2.2⟩,?_⟩
  intro z e he hBe
  let u:=chainExtended (P.D z i) 0 e
  have hCol:∀t:ℝ,∀v:Ambient n,(P.A i 0).holds (concatAmbient (concatAmbient (P.y z) (scalarPoint t)) v)↔
      t∈Ioo (P.a z) (P.c z)∧v=chainExtended (P.D z i) 0 t:=by
    intro t v
    rw [←signMarkerTuple_one,P.hA,P.hDom]
    simp only [P.hy z i,true_and]
    constructor
    · rintro ⟨ht,hv⟩
      rw [chainExtended_agrees _ (P.hac z) 0 (Nat.zero_le _) ht,←P.hX z i 0 (Nat.zero_le _) t ht]
      exact ⟨ht,hv⟩
    · rintro ⟨ht,hv⟩
      rw [chainExtended_agrees _ (P.hac z) 0 (Nat.zero_le _) ht,←P.hX z i 0 (Nat.zero_le _) t ht] at hv
      exact ⟨ht,hv⟩
  have hClose:∀v:Ambient n,C.holds (concatAmbient (cadTuplePoint (P.y z) ![e]) v)↔v=u:=by
    intro v
    rw [signMarkerTuple_one,hC]
    exact actual_wall_closed_fiber_value _ _ (P.hac z) he _ (chainExtended_continuous _ (P.hac z) 0) hCol v
  have hu:G.holds (concatAmbient (P.y z) u):=(hGexact _ _).mpr ⟨e,hBe,(hClose u).mpr rfl⟩
  have hFinite:Set.Finite {v:Ambient n|G.holds (concatAmbient (P.y z) v)}:=by
    apply (Set.finite_singleton u).subset
    intro v hv
    obtain ⟨e',hBe',hv'⟩:=(hGexact _ _).mp hv
    have hz: e'=e:=markerScalarGraph_value_unique hB _ hBe' hBe
    subst e'
    exact (hClose v).mp hv'
  exact hCov (P.y z) hFinite u hu

end
end R604
