module
public import R604.ActualBivariateProjectionCut
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

theorem bivariate_swap_coeff (p:RealBivariate)(i j:ℕ):
    ((Bivariate.swap p).coeff i).coeff j=(p.coeff j).coeff i:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,coeff_add,hp,hq]
  | monomial n a=>
    induction a using Polynomial.induction_on' with
    | add a b ha hb=>simp only [map_add,coeff_add,ha,hb]
    | monomial m r=>
      rw [Bivariate.swap_monomial_monomial]
      by_cases h:i=m <;> by_cases h':j=n <;> simp [coeff_monomial,Finsupp.single_apply,h,h',eq_comm]

theorem bivariate_swap_degree_iff (p:RealBivariate)(M:ℕ):
    (Bivariate.swap p).natDegree≤M↔∀i,(p.coeff i).natDegree≤M:=by
  constructor
  · intro h i
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [←bivariate_swap_coeff]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
  · intro h
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    ext j
    rw [bivariate_swap_coeff,coeff_zero,Polynomial.coeff_eq_zero_of_natDegree_lt ((h j).trans_lt hi)]

/-- All factors of a genuine nonzero bivariate polynomial retain
both degree bounds. This is actual degree additivity in both
variables, using the exact swap automorphism. -/
theorem bivariate_factor_degree {p q:RealBivariate}{M:ℕ}
    (hp:p≠0)(hD:bivariateDegreeLE p M)(h:q∣p):bivariateDegreeLE q M:=by
  obtain ⟨r,rfl⟩:=h
  have hq:q≠0:=left_ne_zero_of_mul hp
  have hr:r≠0:=right_ne_zero_of_mul hp
  constructor
  · have H:=hD.1
    rw [Polynomial.natDegree_mul hq hr] at H
    omega
  · apply (bivariate_swap_degree_iff q M).mp
    have H: (Bivariate.swap (q*r)).natDegree≤M:=(bivariate_swap_degree_iff _ _).mpr hD.2
    rw [map_mul,Polynomial.natDegree_mul (show Bivariate.swap q≠0 by simpa using (Bivariate.swap (R:=ℝ)).injective.ne hq)
      (show Bivariate.swap r≠0 by simpa using (Bivariate.swap (R:=ℝ)).injective.ne hr)] at H
    omega

theorem bivariate_irreducible_primitive {p:RealBivariate}(hp:Irreducible p)(hD:0<p.natDegree):
    p.IsPrimitive:=by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q,hq⟩:=hr
  rcases hp.isUnit_or_isUnit hq with h|h
  · exact Polynomial.isUnit_C.mp h
  · have hDeg:p.natDegree=0:=by
      rw [hq,Polynomial.natDegree_C_mul (by intro h';subst r;simp at hq;exact hp.ne_zero hq),Polynomial.natDegree_eq_zero_of_isUnit h]
    omega

end
end R604
