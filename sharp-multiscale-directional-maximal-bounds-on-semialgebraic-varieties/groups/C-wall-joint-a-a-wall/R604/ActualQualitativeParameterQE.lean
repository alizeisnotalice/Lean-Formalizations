module
public import R604.ActualParameterInfinityBoolean

@[expose] public section
namespace R604
open Polynomial Set
noncomputable section

def parameterCutExistsExpr {n:ℕ}(a:SAExpr (n+1))(E:Finset (MvPolynomial (Fin (n+1)) ℝ)):SAExpr n:=
  let P:=parameterCutPolynomial E
  .conj (parameterCutGuard a E)
    (.disj (parameterInfinityExpr false a)
      (.disj (parameterInfinityExpr true a)
        (.disj (parameterRootExistsExpr P a) (parameterRootExistsExpr P.derivative a))))

theorem parameterCutExistsExpr_exact {n:ℕ}(a:SAExpr (n+1))(E:Finset (MvPolynomial (Fin (n+1)) ℝ))
    (y:Ambient n)(hE:E⊆a.atoms)(hg:(parameterCutGuard a E).holds y):
    (parameterCutExistsExpr a E).holds y↔∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  let P:=parameterPolynomialSpecialize (parameterCutPolynomial E) y
  obtain ⟨hnz,hcut⟩:=actual_parameter_cut_branch a E y hE hg
  have hp:P≠0:=hnz
  have hC:(trueFiberExpr a y).realCut⊆P.roots.toFinset:=hcut
  have h1:=actual_parameterInfinityExpr_exterior false a y P hp hC
  have h2:=actual_parameterInfinityExpr_exterior true a y P hp hC
  have hd:parameterPolynomialSpecialize (parameterCutPolynomial E).derivative y=P.derivative:=by
    simp [P,parameterPolynomialSpecialize,Polynomial.derivative_map]
  simp only [parameterCutExistsExpr,SAExpr.holds,hg,true_and,parameterRootExistsExpr_exact,
    h1,h2,Bool.false_eq_true,if_false,if_true,hd]
  simp_rw [←trueFiberExpr_evaluation]
  rw [actual_external_exists_iff_sample _ P hp hC]
  change _↔∃t∈externalSample P,(trueFiberExpr a y).holds (scalarPoint t)
  simp only [externalSample,Finset.mem_insert,Finset.mem_union]
  constructor
  · rintro (h|h|⟨t,ht,h⟩|⟨t,ht,h⟩)
    · exact ⟨_,Or.inl rfl,h⟩
    · exact ⟨_,Or.inr (Or.inl rfl),h⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inl ht)),h⟩
    · exact ⟨t,Or.inr (Or.inr (Or.inr ht)),h⟩
  · rintro ⟨t,ht,h⟩
    rcases ht with rfl|rfl|ht|ht
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨t,ht,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t,ht,h⟩))

/-- Exact actual one-variable existential elimination in arbitrary
finite parameter dimension. The result is a genuine finite Boolean
formula of real polynomials in the retained parameters. This is
qualitative Tarski elimination only: the exhaustive construction
does not provide the required fixed-dimensional polynomial bound. -/
def eliminateLastExistential {n:ℕ}(a:SAExpr (n+1)):SAExpr n:=
  SAExpr.orList (a.atoms.powerset.toList.map (parameterCutExistsExpr a))

theorem actual_eliminate_last_existential {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (eliminateLastExistential a).holds y↔∃t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  classical
  simp only [eliminateLastExistential,SAExpr.orList_exact,List.mem_map,Finset.mem_toList,
    Finset.mem_powerset]
  constructor
  · rintro ⟨b,⟨E,hE,rfl⟩,h⟩
    have hg:(parameterCutGuard a E).holds y:=h.1
    exact (parameterCutExistsExpr_exact a E y hE hg).mp h
  · intro h
    obtain ⟨E,hE,hg⟩:=parameterCutGuard_coverage a y
    exact ⟨_,⟨E,hE,rfl⟩,(parameterCutExistsExpr_exact a E y hE hg).mpr h⟩

theorem actual_eliminate_last_universal {n:ℕ}(a:SAExpr (n+1))(y:Ambient n):
    (SAExpr.neg (eliminateLastExistential (.neg a))).holds y↔
      ∀t:ℝ,a.holds (concatAmbient y (scalarPoint t)):=by
  simp [SAExpr.holds,actual_eliminate_last_existential]

end
end R604
