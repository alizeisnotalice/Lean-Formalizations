module
public import R533.ActualBezoutMaximalHeight
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public section
namespace R533.Actual
open MvPolynomial
noncomputable section

theorem bezout_polynomial_factor_order {K:Type*}[Field K](q:Polynomial K)(hq:q≠0):
    ∃r:Polynomial K,q=Polynomial.X^q.natTrailingDegree*r∧r.eval 0≠0:=by
  have H:Polynomial.X^q.natTrailingDegree∣q:=Polynomial.X_pow_dvd_iff.2 (fun i hi=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  obtain ⟨r,hr⟩:=H
  refine ⟨r,hr,?_⟩
  have hR:r≠0:=by intro he;apply hq;rw[hr,he,mul_zero]
  have H':q.natTrailingDegree=q.natTrailingDegree+r.natTrailingDegree:=by
    conv_lhs=>rw[hr]
    rw[Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hR,Polynomial.natTrailingDegree_X_pow]
  have hR0:r.natTrailingDegree=0:=by omega
  rcases Polynomial.natTrailingDegree_eq_zero.mp hR0 with h|h
  · exact False.elim (hR h)
  · rwa[←Polynomial.coeff_zero_eq_eval_zero]

theorem bezout_parameter_disjoint {K ι:Type*}[Field K]
    (M:Ideal (MvPolynomial ι K))[M.IsMaximal](P:Ideal (MvPolynomial ι (Polynomial K)))[P.IsPrime]
    (hPN:P≤M.comap bezoutSpec)(hParam:MvPolynomial.C Polynomial.X∉P):
    Disjoint ((nonZeroDivisors (Polynomial K)).map (MvPolynomial.C (σ:=ι)):Set (MvPolynomial ι (Polynomial K))) (P:Set _):=by
  apply Set.disjoint_left.2
  rintro p ⟨q,hq,rfl⟩ hp
  have hq0:q≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hq
  obtain ⟨r,hr,hr0⟩:=bezout_polynomial_factor_order q hq0
  rw[hr,map_mul,map_pow] at hp
  have hR:MvPolynomial.C r∈P:=by
    rcases Ideal.IsPrime.mem_or_mem inferInstance hp with H|H
    · exact False.elim (hParam (Ideal.IsPrime.mem_of_pow_mem inferInstance _ H))
    · exact H
  have hM:MvPolynomial.C (r.eval 0)∈M:=by
    have H:=hPN hR
    change bezoutSpec (MvPolynomial.C r)∈M at H
    simpa [bezoutSpec,MvPolynomial.map_C] using H
  have hUnit:IsUnit (MvPolynomial.C (r.eval 0):MvPolynomial ι K):=
    (isUnit_iff_ne_zero.mpr hr0).map MvPolynomial.C
  exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem M hM hUnit)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Every actual isolated maximal ideal of the special system annihilates
the specialization of a relation in the generic perturbed ideal. -/
theorem bezout_generic_relation_specializes {K ι:Type*}[Field K][Fintype ι][DecidableEq ι]
    (f:ι→MvPolynomial ι K)(d:ι→ℕ)
    (M:Ideal (MvPolynomial ι K))[M.IsMaximal](hM:M∈(Ideal.span (Set.range f)).minimalPrimes)
    (p:MvPolynomial ι (Polynomial K))
    (hp:MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) p∈bezoutGenericIdeal f d):
    bezoutSpec p∈M:=by
  obtain ⟨P,hP,hDef,hPN,hParam⟩:=bezout_deform_prime f d M hM (bezout_special_maximal_height M)
  let R:=MvPolynomial ι (Polynomial K)
  let F:=MvPolynomial ι (RatFunc K)
  let S:Submonoid R:=(nonZeroDivisors (Polynomial K)).map MvPolynomial.C
  haveI:P.IsPrime:=hP
  have hdisj:Disjoint (S:Set R) (P:Set R):=bezout_parameter_disjoint M P hPN hParam
  have hMap:bezoutGenericIdeal f d≤P.map (algebraMap R F):=by
    apply Ideal.span_le.2
    rintro g ⟨i,rfl⟩
    rw[←bezout_deform_generic f d i]
    exact Ideal.mem_map_of_mem _ (hDef (Ideal.subset_span ⟨i,rfl⟩))
  have hMp:(algebraMap R F) p∈P.map (algebraMap R F):=hMap hp
  have hEq: (P.map (algebraMap R F)).comap (algebraMap R F)=P:=
    IsLocalization.under_map_of_isPrime_disjoint S F hP hdisj
  have hp':p∈P:=by rw[←hEq];exact hMp
  exact hPN hp'

end
end R533.Actual
