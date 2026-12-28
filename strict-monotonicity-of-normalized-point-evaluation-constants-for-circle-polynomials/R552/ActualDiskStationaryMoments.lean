module
public import R552.ActualWeightedComplexStationarity
public import R552.ActualDiskCauchyAlgebra
public import Mathlib.Data.Multiset.Replicate
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskFactorPolynomial (s:Multiset ℂ):Polynomial ℂ:=
  (s.map fun z=>1-Polynomial.C (conj z)*Polynomial.X).prod

theorem diskFactorPolynomial_degree (s:Multiset ℂ):(diskFactorPolynomial s).natDegree≤s.card:=by
  classical
  induction s using Multiset.induction_on with
  | empty => simp[diskFactorPolynomial]
  | cons a s ih =>
    have hh:(1-Polynomial.C (conj a)*Polynomial.X:Polynomial ℂ).natDegree≤1 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
    change ((s.cons a).map fun z=>1-Polynomial.C (conj z)*Polynomial.X).prod.natDegree≤_
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    exact (natDegree_mul_le_of_le hh ih).trans (by omega)

theorem diskFactorPolynomial_eval (s:Multiset ℂ)(w:ℂ):(diskFactorPolynomial s).eval w=(s.map fun z=>1-conj z*w).prod:=by
  simp [diskFactorPolynomial,eval_multiset_prod,Multiset.map_map,Function.comp_def]

theorem diskFactorPolynomial_split {s:Multiset ℂ}{t:ℂ}{j:ℕ}(hj:j≤s.count t)(w:ℂ):
    (diskFactorPolynomial s).eval w=(1-conj t*w)^j*(diskFactorPolynomial (s-Multiset.replicate j t)).eval w:=by
  classical
  have hle:=Multiset.le_count_iff_replicate_le.mp hj
  have he:Multiset.replicate j t+(s-Multiset.replicate j t)=s:=add_tsub_cancel_of_le hle
  calc
    _=(diskFactorPolynomial (Multiset.replicate j t+(s-Multiset.replicate j t))).eval w:=congrArg (fun u=>(diskFactorPolynomial u).eval w) he.symm
    _=_:=by simp [diskFactorPolynomial_eval,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate]

/-- Arbitrary allowed powers of the pole ratio are genuine polynomial
stationary variations, including zero-padded factors. -/
theorem actual_disk_stationary_moments {n:ℕ}{p r:ℝ}{α:Multiset ℂ}{A:Polynomial ℂ}
    (hp:0<p)(hr0:0<r)(hr1:r<1)(hcard:α.card=n)(hα:∀t∈α,‖t‖<1)
    (hfac:∀w:ℂ,A.eval w=(α.map fun t=>1-conj t*w).prod)
    (hAd:A.natDegree≤n)(hA0:A.eval 0=1)
    (hmin:∀D:Polynomial ℂ,D.natDegree≤n→D.eval 0=1→diskWeightedObjective n p r A≤diskWeightedObjective n p r D)
    (hfree:∀z:ℂ,‖z‖≤1→A.eval z≠0)
    {I:ℝ}(hI:0<I){t:ℂ}(ht:‖t‖<1){j:ℕ}(hj:0<j)(hj':j≤α.count t):
    (∫x:CirclePoint,(diskBoundaryDensity α p r I (AddCircle.toCircle x:ℂ):ℂ)*
      ((AddCircle.toCircle x:ℂ)/(1-conj t*(AddCircle.toCircle x:ℂ)))^j ∂circleProbability)=0:=by
  classical
  let β:=α-Multiset.replicate j t
  let B:Polynomial ℂ:=Polynomial.X^j*diskFactorPolynomial β
  have hβ:β.card=n-j:=by
    unfold β
    rw[Multiset.card_sub (Multiset.le_count_iff_replicate_le.mp hj'),Multiset.card_replicate,hcard]
  have hjN:j≤n:=hj'.trans (by rw[←hcard];exact Multiset.count_le_card _ _)
  have hBd:B.natDegree≤n:=by
    unfold B
    apply (natDegree_mul_le_of_le (show (Polynomial.X^j:Polynomial ℂ).natDegree≤j by simp) (diskFactorPolynomial_degree β)).trans
    rw[hβ]
    omega
  have hB0:B.eval 0=0:=by simp[B,zero_pow hj.ne']
  have H:=actual_weighted_stationarity_complex hp hr0 hr1 A B hAd hA0 hBd hB0 hmin hfree
  have hratio (x:CirclePoint):B.eval (AddCircle.toCircle x:ℂ)/A.eval (AddCircle.toCircle x:ℂ)=
      ((AddCircle.toCircle x:ℂ)/(1-conj t*(AddCircle.toCircle x:ℂ)))^j:=by
    let z:ℂ:=AddCircle.toCircle x
    have hz:‖z‖=1:=Circle.norm_coe _
    have hden:=diskH_den_ne ht hz
    have he:A.eval z=(1-conj t*z)^j*(diskFactorPolynomial β).eval z:=by
      rw[hfac,←diskFactorPolynomial_eval,diskFactorPolynomial_split hj']
    have hq:(diskFactorPolynomial β).eval z≠0:=by
      intro h
      exact hfree z hz.le (by rw[he,h,mul_zero])
    change B.eval z/A.eval z=(z/(1-conj t*z))^j
    rw[he,show B.eval z=z^j*(diskFactorPolynomial β).eval z by simp[B],div_pow]
    field_simp
  have hdens(x:CirclePoint):diskBoundaryDensity α p r I (AddCircle.toCircle x:ℂ)=
      (‖A.eval (AddCircle.toCircle x:ℂ)‖^p/‖1-(r:ℂ)*(AddCircle.toCircle x:ℂ)‖^((n:ℝ)*p+2))/I:=by
    unfold diskBoundaryDensity
    have hz:‖(AddCircle.toCircle x:ℂ)‖=1:=Circle.norm_coe _
    rw[diskAnalyticPower_norm_sq α p r hcard hfac (fun u hu=>by rw[hz,mul_one];exact hα u hu)
      (by rw[hz,mul_one,abs_of_pos hr0];exact hr1),show 2+(n:ℝ)*p=(n:ℝ)*p+2 by ring]
  simp_rw[hdens,←hratio,Complex.ofReal_div,div_mul_eq_mul_div]
  rw[integral_div]
  have hcomp:(∫x:CirclePoint,((‖A.eval (AddCircle.toCircle x:ℂ)‖^p/
    ‖1-(r:ℂ)*(AddCircle.toCircle x:ℂ)‖^((n:ℝ)*p+2):ℝ):ℂ)*
    (B.eval (AddCircle.toCircle x:ℂ)/A.eval (AddCircle.toCircle x:ℂ)) ∂circleProbability)=0:=H
  have hcomp':(∫x:CirclePoint,((‖A.eval (AddCircle.toCircle x:ℂ)‖^p:ℝ):ℂ)*
    (B.eval (AddCircle.toCircle x:ℂ)/A.eval (AddCircle.toCircle x:ℂ))/
    ((‖1-(r:ℂ)*(AddCircle.toCircle x:ℂ)‖^((n:ℝ)*p+2):ℝ):ℂ) ∂circleProbability)=0:=by
    simpa only [Complex.ofReal_div,div_mul_eq_mul_div] using hcomp
  rw[hcomp',zero_div]
end R552
