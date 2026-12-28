module
public import R533.ActualBezoutPrimeSpecialization

@[expose] public section
namespace R533.Actual
open Finset
open scoped BigOperators
noncomputable section

/-- Finite rational coefficients can be cleared and divided by their common
order of vanishing at the parameter zero. At least one resulting coefficient
has nonzero constant term. -/
theorem bezout_normalize_fractions {K α:Type*}[Field K][Finite α]
    (v:α→RatFunc K)(hv:∃j,v j≠0):
    ∃u:RatFunc K,∃q:α→Polynomial K,u≠0∧
      (∀i,algebraMap (Polynomial K) (RatFunc K) (q i)=u*v i)∧∃j,(q j).eval 0≠0:=by
  classical
  let R:=Polynomial K
  let F:=RatFunc K
  obtain ⟨b,hb⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
  choose p hp using hb
  have hp'(i:α):algebraMap R F (p i)=algebraMap R F (b:R)*v i:=by simpa only[Algebra.smul_def] using hp i
  have hb0:(b:R)≠0:=mem_nonZeroDivisors_iff_ne_zero.mp b.2
  have hbF:algebraMap R F (b:R)≠0:=by
    intro H
    exact hb0 (RatFunc.algebraMap_injective K (H.trans (map_zero _).symm))
  obtain ⟨j,hj⟩:=hv
  have hpj:p j≠0:=by
    intro H
    have H':algebraMap R F (b:R)*v j=0:=by rw[←hp',H,map_zero]
    exact (mul_ne_zero hbF hj) H'
  have hEx:∃n:ℕ,∃i:α,(p i).coeff n≠0:=⟨(p j).natTrailingDegree,j,Polynomial.coeff_natTrailingDegree_ne_zero.2 hpj⟩
  let n:=Nat.find hEx
  have hN:∃i:α,(p i).coeff n≠0:=Nat.find_spec hEx
  have hLess(i:α)(m:ℕ)(hm:m<n):(p i).coeff m=0:=by
    by_contra! H
    exact (Nat.find_min' hEx (show ∃i:α,(p i).coeff m≠0 from ⟨i,H⟩)).not_gt hm
  have hDiv(i:α):Polynomial.X^n∣p i:=Polynomial.X_pow_dvd_iff.2 (hLess i)
  choose q hq using hDiv
  let s:=algebraMap R F (Polynomial.X^n)
  have hs:s≠0:=by
    intro H
    exact (pow_ne_zero n (Polynomial.X_ne_zero (R:=K))) (RatFunc.algebraMap_injective K (H.trans (map_zero _).symm))
  let u:=algebraMap R F (b:R)/s
  refine ⟨u,q,div_ne_zero hbF hs,fun i=>?_,?_⟩
  · have H:=hp' i
    rw[hq i,map_mul] at H
    unfold u
    rw[div_mul_eq_mul_div]
    apply (eq_div_iff hs).2
    change s*algebraMap R F (q i)=_ at H
    exact (mul_comm _ _).trans H
  · obtain ⟨i,hi⟩:=hN
    refine ⟨i,?_⟩
    rw[hq i] at hi
    have he:(Polynomial.X^n*q i).coeff n=(q i).coeff 0:=by
      simpa only[zero_add] using Polynomial.coeff_X_pow_mul (q i) n 0
    rw[he,Polynomial.coeff_zero_eq_eval_zero] at hi
    exact hi
end
end R533.Actual
