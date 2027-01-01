module
public import R604.ActualRationalSturmDifferenceExpr

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

abbrev ParameterPolynomial (n:ℕ):=Polynomial (MvPolynomial (Fin n) ℝ)

def parameterPolynomialSpecialize {n:ℕ}(P:ParameterPolynomial n)(x:Ambient n):Polynomial ℝ:=
  P.map (MvPolynomial.eval (fun i=>x i))

def rationalizeParameterPolynomial {n:ℕ}(P:ParameterPolynomial n):ParameterRationalPolynomial n:=
  P.coeffList.reverse.map ParameterRational.ofPolynomial

theorem rationalizeParameterPolynomial_valid {n:ℕ}(P:ParameterPolynomial n)(x:Ambient n):
    (rationalizeParameterPolynomial P).valid x:=by
  intro r hr
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hr
  exact ParameterRational.ofPolynomial_valid _ _

theorem rationalizeParameterPolynomial_value {n:ℕ}(P:ParameterPolynomial n)(x:Ambient n):
    (rationalizeParameterPolynomial P).value x=parameterPolynomialSpecialize P x:=by
  rw [rationalPolynomial_value_coeffList]
  simp only [rationalizeParameterPolynomial,List.map_map,Function.comp_def,
    ParameterRational.ofPolynomial_value]
  change Polynomial.ofCoeffList (P.coeffList.reverse.map (MvPolynomial.eval (fun i=>x i)))=_
  rw [←Polynomial.map_ofCoeffList,Polynomial.ofCoeffList_reverse_coeffList]
  rfl

def parameterTarskiExpr {n:ℕ}(P Q:ParameterPolynomial n)(k:ℤ):SAExpr n:=
  rationalSturmDifferenceExpr (rationalizeParameterPolynomial P)
    (rationalizeParameterPolynomial (P.derivative*Q)) k

theorem parameterPolynomialSpecialize_derivative_mul {n:ℕ}(P Q:ParameterPolynomial n)(x:Ambient n):
    parameterPolynomialSpecialize (P.derivative*Q) x=
      (parameterPolynomialSpecialize P x).derivative*parameterPolynomialSpecialize Q x:=by
  simp [parameterPolynomialSpecialize,Polynomial.derivative_map]

/-- Exact joint semialgebraic value set for an unrestricted polynomial
Tarski query over all real parameters, including those making the
entire input polynomial vanish. No output value is presumed and no
enumeration of actual roots is required at the parameter stage. -/
theorem parameterTarskiExpr_exact {n:ℕ}(P Q:ParameterPolynomial n)(k:ℤ)(x:Ambient n):
    (parameterTarskiExpr P Q k).holds x↔
      tarskiQueryOn (parameterPolynomialSpecialize P x) (parameterPolynomialSpecialize Q x) univ=k:=by
  rw [parameterTarskiExpr,rationalSturmDifferenceExpr_exact,
    rationalizeParameterPolynomial_value,rationalizeParameterPolynomial_value,
    parameterPolynomialSpecialize_derivative_mul,
    tarskiQueryOn_univ_eq_sturmSignVariations_sub]
  exact ⟨fun h=>h.2.2,fun h=>⟨rationalizeParameterPolynomial_valid _ _,
    rationalizeParameterPolynomial_valid _ _,h⟩⟩

end
end R604
