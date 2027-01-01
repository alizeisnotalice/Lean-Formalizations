module
public import R604.ActualRootGapSamples
public import R604.ActualParameterizedCutBranches

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem scalarGraphPoint_concat (t y:ℝ):
    concatAmbient (scalarPoint t) (scalarPoint y)=scalarGraphPoint t y:=by
  ext i
  fin_cases i <;> rfl

theorem mvToBivariate_saEval (p:MvPolynomial (Fin 2) ℝ)(t y:ℝ):
    bivariateEval (mvToBivariate p) t y=saEval p (scalarGraphPoint t y):=by
  rw [mvToBivariate_eval]
  rfl

theorem actual_cut_nonzero_atom (a:SAExpr 2){p:MvPolynomial (Fin 2) ℝ}
    (hp:p∈a.atoms)(hNZ:p≠0){t y:ℝ}
    (hRoot:bivariateEval (mvToBivariate p) t y=0):
    bivariateEval (mvToBivariate a.cutPolynomial) t y=0:=by
  rw [mvToBivariate_saEval] at *
  unfold saEval SAExpr.cutPolynomial
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp,hNZ⟩) hRoot

theorem actual_fiberCut_subset (a:SAExpr 2)(t:ℝ)
    (hNZ:bivariateAt (mvToBivariate a.cutPolynomial) t≠0):
    (trueFiberExpr a (scalarPoint t)).realCut⊆
        (bivariateAt (mvToBivariate a.cutPolynomial) t).roots.toFinset:=by
  classical
  intro y hy
  let A:=trueFiberExpr a (scalarPoint t)
  have ht0:(mvToUnivariate A.cutPolynomial).eval y=0:=
    (Polynomial.mem_roots (mvToUnivariate_ne_zero A.cutPolynomial_ne_zero)).mp (Multiset.mem_toFinset.mp hy)
  rw [mvToUnivariate_eval] at ht0
  unfold SAExpr.cutPolynomial saEval at ht0
  rw [map_prod] at ht0
  obtain ⟨r,hr,hrz⟩:=Finset.prod_eq_zero_iff.mp ht0
  obtain ⟨hrA,hrNZ⟩:=Finset.mem_filter.mp hr
  change r∈(a.subst (scalarFiberPolynomials (m:=1) (scalarPoint t))).atoms at hrA
  rw [SAExpr.atoms_subst_actual] at hrA
  obtain ⟨p,hpa,rfl⟩:=Finset.mem_image.mp hrA
  have hn:p≠0:=by
    intro h;apply hrNZ;rw [h];simp [saPolynomialSubst]
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hNZ).mpr
  change bivariateEval (mvToBivariate a.cutPolynomial) t y=0
  apply actual_cut_nonzero_atom a hpa hn
  rw [mvToBivariate_saEval,←scalarGraphPoint_concat]
  change saEval (saPolynomialSubst (scalarFiberPolynomials (m:=1) (scalarPoint t)) p) (scalarPoint y)=0 at hrz
  rw [saPolynomialSubst_eval,scalarFiberPolynomials_map] at hrz
  exact hrz

end
end R604
