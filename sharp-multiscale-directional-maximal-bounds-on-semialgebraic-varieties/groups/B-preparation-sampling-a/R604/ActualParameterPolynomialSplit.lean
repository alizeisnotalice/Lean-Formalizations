module
public import R604.ActualParameterPolynomialTarski

@[expose] public section
namespace R604
open Polynomial
noncomputable section

def splitLastPolynomial {n:ℕ}:MvPolynomial (Fin (n+1)) ℝ→+*ParameterPolynomial n:=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.addCases (fun i=>Polynomial.C (MvPolynomial.X i)) (fun _=>Polynomial.X))

theorem splitLastPolynomial_eval {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(y:Ambient n)(t:ℝ):
    (parameterPolynomialSpecialize (splitLastPolynomial p) y).eval t=
      saEval p (concatAmbient y (scalarPoint t)):=by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [splitLastPolynomial,parameterPolynomialSpecialize,saEval]
  | add p q hp hq=>
    simp [map_add,parameterPolynomialSpecialize,saEval] at hp hq ⊢
    rw [hp,hq]
  | mul_X p i hp=>
    simp only [map_mul,parameterPolynomialSpecialize,Polynomial.map_mul,Polynomial.eval_mul,saEval] at hp ⊢
    rw [hp]
    congr 1
    induction i using Fin.addCases <;>
      simp [splitLastPolynomial,concatAmbient,scalarPoint]

theorem splitLastPolynomial_specialization {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℝ)(y:Ambient n):
    parameterPolynomialSpecialize (splitLastPolynomial p) y=
      mvToUnivariate (saPolynomialSubst (scalarFiberPolynomials (m:=1) y) p):=by
  apply Polynomial.funext
  intro t
  rw [splitLastPolynomial_eval,mvToUnivariate_eval,saPolynomialSubst_eval,scalarFiberPolynomials_map]

end
end R604
