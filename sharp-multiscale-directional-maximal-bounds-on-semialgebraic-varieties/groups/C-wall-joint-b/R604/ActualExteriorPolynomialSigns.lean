module
public import R604.ActualParameterBooleanRootQuery
public import Mathlib.Analysis.Polynomial.Order

@[expose] public section
namespace R604
open Polynomial SignType Set
noncomputable section

theorem actual_polynomial_sign_beyond_roots (p:Polynomial ℝ)(B:ℝ)
    (h:∀r:ℝ,p.IsRoot r → r < B):
    sign (p.eval B)=sign p.leadingCoeff:=by
  rcases le_total p.leadingCoeff 0 with hn|hp
  · rw [sign_neg (Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos h hn)]
    symm
    apply sign_eq_neg_one_iff.mpr
    have hnz:p.leadingCoeff≠0:=by
      intro hz
      have hp:p=0:=Polynomial.leadingCoeff_eq_zero.mp hz
      exact lt_irrefl B (h B (by simp [hp]))
    exact lt_of_le_of_ne hn hnz
  · rw [sign_pos (Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg h hp)]
    symm
    apply sign_eq_one_iff.mpr
    have hnz:p.leadingCoeff≠0:=by
      intro hz
      have hp:p=0:=Polynomial.leadingCoeff_eq_zero.mp hz
      exact lt_irrefl B (h B (by simp [hp]))
    exact lt_of_le_of_ne hp (Ne.symm hnz)

theorem actual_polynomial_exterior_sign (p:Polynomial ℝ)(B:ℝ)(negative:Bool)
    (h: p≠0 → ∀r:ℝ,p.IsRoot r → |r| < B):
    sign (p.eval (if negative then -B else B))=
      sign (rationalInfinityValue p negative):=by
  by_cases hp:p=0
  · simp [hp,rationalInfinityValue]
  · cases negative
    · simp only [Bool.false_eq_true,if_false,rationalInfinityValue,one_mul]
      exact actual_polynomial_sign_beyond_roots p B (fun r hr=>(abs_lt.mp (h hp r hr)).2)
    · simp only [Bool.true_eq,if_true,rationalInfinityValue]
      have H:=actual_polynomial_sign_beyond_roots (p.comp (-X)) B (by
        intro r hr
        have ha:p.IsRoot (-r):=by simpa [Polynomial.IsRoot,Polynomial.eval_comp] using hr
        have hab:=abs_lt.mp (h hp (-r) ha)
        linarith [hab.1])
      rw [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,
        Polynomial.leadingCoeff_comp (by simp)] at H
      simpa [mul_comm] using H

theorem actual_parameter_atom_exterior_sign {n:ℕ}(a:SAExpr (n+1))(y:Ambient n)(P:Polynomial ℝ)
    (hp:P≠0)(hCut:(trueFiberExpr a y).realCut⊆P.roots.toFinset)
    (p:MvPolynomial (Fin (n+1)) ℝ)(hpa:p∈a.atoms)(negative:Bool):
    let Q:=parameterPolynomialSpecialize (splitLastPolynomial p) y
    sign (Q.eval (if negative then -(P.cauchyBound:ℝ) else (P.cauchyBound:ℝ)))=
      sign (rationalInfinityValue Q negative):=by
  let Q:=parameterPolynomialSpecialize (splitLastPolynomial p) y
  apply actual_polynomial_exterior_sign
  intro hq r hr
  let q:=saPolynomialSubst (scalarFiberPolynomials (m:=1) y) p
  have hsq:Q=mvToUnivariate q:=splitLastPolynomial_specialization p y
  have hqa:q∈(trueFiberExpr a y).atoms:=by
    change q∈(a.subst _).atoms
    rw [SAExpr.atoms_subst_actual]
    exact Finset.mem_image.mpr ⟨p,hpa,rfl⟩
  have hqNZ:q≠0:=by intro he;apply hq;change Q=0;rw [hsq,he];exact map_zero _
  have hqroot:saEval q (scalarPoint r)=0:=by
    rw [←mvToUnivariate_eval,←hsq];exact hr
  have hCutr:r∈(trueFiberExpr a y).realCut:=by
    by_contra H
    exact (trueFiberExpr a y).realCut_nonzero H q hqa hqNZ hqroot
  have hPr:P.IsRoot r:=(Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp (hCut hCutr))
  have H:=Polynomial.IsRoot.norm_lt_cauchyBound hp hPr
  exact_mod_cast H

end
end R604
