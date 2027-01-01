module
public import R604.ActualRankGraphWallComponents

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def wallVerticalFiber (a:SAExpr 2)(Q:MvPolynomial (Fin 2) ℝ)(t:ℝ):Set (Ambient 2):=
  (fun y:ℝ=>scalarGraphPoint t y) '' {y|a.holds (scalarGraphPoint t y)∧saEval Q (scalarGraphPoint t y)≠0}

theorem continuous_verticalScalarGraphPoint (t:ℝ):
    Continuous (fun y:ℝ=>scalarGraphPoint t y):=by
  apply (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

theorem actual_wall_vertical_fiber_count (a:SAExpr 2)(Q:MvPolynomial (Fin 2) ℝ)
    (t:ℝ)(D L:ℕ)(hSize:a.size≤D)(hDegree:a.degree≤D)(hQ:Q.totalDegree≤L):
    Finite (actualTopologicalComponents (wallVerticalFiber a Q t))∧
      Nat.card (actualTopologicalComponents (wallVerticalFiber a Q t))≤2*((D+3)*(D+L)+1):=by
  let φ:=scalarFiberPolynomials (m:=1) (scalarPoint t)
  let b:=SAExpr.conj (trueFiberExpr a (scalarPoint t)) (.neg (.eqZero (saPolynomialSubst φ Q)))
  have hB:b.scalarSet={y|a.holds (scalarGraphPoint t y)∧saEval Q (scalarGraphPoint t y)≠0}:=by
    ext y
    simp only [SAExpr.scalarSet,mem_setOf_eq,b,SAExpr.holds,trueFiberExpr_evaluation,scalarGraphPoint_concat]
    change (_ ∧ ¬saEval (saPolynomialSubst φ Q) (scalarPoint y)=0)↔_
    rw [saPolynomialSubst_eval,scalarFiberPolynomials_map,scalarGraphPoint_concat]
  have hS:b.size≤D+3:=by
    simp only [b,SAExpr.size,trueFiberExpr_size]
    omega
  have hD:b.degree≤D+L:=by
    simp only [b,SAExpr.degree,max_le_iff]
    refine ⟨(trueFiberExpr_degree a _).trans (by omega),?_⟩
    have H:=saPolynomialSubst_degree φ (L:=1)
      (scalarFiberPolynomials_degree (scalarPoint t)) Q
    simp only [mul_one] at H
    exact H.trans (hQ.trans (by omega))
  let F:=fun y:ℝ=>scalarGraphPoint t y
  have H:=actual_component_bound_continuous_cutImage b.realCut b.scalarSet F
    (continuous_verticalScalarGraphPoint t).continuousOn
    (fun x hx y _ hxy hl=>b.same_label_interval_subset hx hxy hl)
  rw [hB] at H
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (b.realCut_card.trans (Nat.mul_le_mul hS hD)) _))⟩

end
end R604
