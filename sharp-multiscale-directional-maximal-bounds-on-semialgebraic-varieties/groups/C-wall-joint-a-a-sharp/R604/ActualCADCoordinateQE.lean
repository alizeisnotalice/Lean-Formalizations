module
public import R604.ActualCADQuantitativeBlock

@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section

def cadCoordinateRestriction {n k:ℕ}(i:Fin n):MvPolynomial (Fin (k+n)) ℝ:=
  MvPolynomial.X (Fin.natAdd k i)

def cadCoordinateGraphExpr {n k:ℕ}(e:Fin k↪Fin n):SAExpr (k+n):=
  SAExpr.andList ((Finset.univ:Finset (Fin k)).toList.map
      (fun i=>.eqZero (MvPolynomial.X (Fin.castAdd n i)-cadCoordinateRestriction (k:=k) (e i))))

theorem cadCoordinateGraphExpr_exact {n k:ℕ}(e:Fin k↪Fin n)(y:Ambient k)(x:Ambient n):
    (cadCoordinateGraphExpr e).holds (concatAmbient y x)↔coordinateProjection e x=y:=by
  simp only [cadCoordinateGraphExpr,SAExpr.andList_exact,List.mem_map,Finset.mem_toList,
    Finset.mem_univ,true_and,forall_exists_index]
  constructor
  · intro h
    ext i
    have H:=h _ i rfl
    change MvPolynomial.eval _ _=0 at H
    symm
    simpa [MvPolynomial.eval_sub,MvPolynomial.eval_X,cadCoordinateRestriction,concatAmbient,sub_eq_zero,coordinateProjection] using H
  · intro h a i he
    subst a
    change MvPolynomial.eval _ _=0
    have H:=congrArg (fun z:Ambient k=>z i) h
    simpa [MvPolynomial.eval_sub,MvPolynomial.eval_X,cadCoordinateRestriction,concatAmbient,sub_eq_zero,coordinateProjection] using H.symm

theorem cadCoordinateGraphExpr_bound {n k:ℕ}(e:Fin k↪Fin n):
    (cadCoordinateGraphExpr e).size≤1+k*2∧(cadCoordinateGraphExpr e).degree≤1:=by
  unfold cadCoordinateGraphExpr
  have H:=SAExpr.andList_bound ((Finset.univ:Finset (Fin k)).toList.map
      (fun i=>.eqZero (MvPolynomial.X (Fin.castAdd n i)-cadCoordinateRestriction (k:=k) (e i)))) (D:=1) (by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    refine ⟨by simp [SAExpr.size],?_⟩
    change (MvPolynomial.X (Fin.castAdd n i)-cadCoordinateRestriction (k:=k) (e i)).totalDegree≤1
    exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [cadCoordinateRestriction]))
  simpa using H

theorem cadCoordinateRestriction_map {n k:ℕ}(y:Ambient k)(x:Ambient n):
    saPolynomialMap (cadCoordinateRestriction (n:=n) (k:=k)) (concatAmbient y x)=x:=by
  ext i
  simp [saPolynomialMap,cadCoordinateRestriction,saEval,concatAmbient]

/-- Actual quantitative coordinate projection of a semialgebraic set
onto any specified free-coordinate subset, by exact graph coupling
and the genuine arbitrary-dimensional QE construction. -/
theorem actual_cad_coordinate_quantitative_qe {n k D:ℕ}(a:SAExpr n)
    (hA:a.size≤D)(hD:a.degree≤D)(e:Fin k↪Fin n):
    ∃b:SAExpr k,b.size≤cadExistBlockBudget k n (D+2*k+2)∧
      b.degree≤cadExistBlockBudget k n (D+2*k+2)∧
      b.denotation=coordinateProjection e '' a.denotation:=by
  let A:=a.subst (cadCoordinateRestriction (n:=n) (k:=k))
  let G:=cadCoordinateGraphExpr e
  let q:=SAExpr.conj A G
  have hG:G.size≤1+k*2∧G.degree≤1:=cadCoordinateGraphExpr_bound e
  have hA':A.size≤D:=by simpa [A,SAExpr.subst_size] using hA
  have hD':A.degree≤D:=by
    have H:=SAExpr.subst_degree (L:=1) (cadCoordinateRestriction (n:=n) (k:=k)) (fun i=>by simp [cadCoordinateRestriction]) a
    exact H.trans (by simpa using hD)
  have hq1:q.size≤D+2*k+2:=by
    change 1+A.size+G.size≤_
    omega
  have hq2:q.degree≤D+2*k+2:=by
    change max A.degree G.degree≤_
    exact max_le (by omega) (by omega)
  obtain ⟨b,hb,hbd,hB⟩:=actual_cad_quantitative_block_existential q hq1 hq2
  refine ⟨b,hb,hbd,?_⟩
  ext y
  change b.holds y↔y∈coordinateProjection e '' a.denotation
  rw [hB]
  simp only [q,SAExpr.holds,A,SAExpr.subst_holds,cadCoordinateRestriction_map,G,cadCoordinateGraphExpr_exact]
  exact Iff.rfl

end
end R604
