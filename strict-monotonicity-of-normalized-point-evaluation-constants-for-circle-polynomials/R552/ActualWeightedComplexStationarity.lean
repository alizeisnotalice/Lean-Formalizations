module
public import R552.ActualWeightedStationarity
public import R552.ActualComplexStationarity
public import R552.ActualDiskCauchy
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate
/-- Genuine complex stationarity at an arbitrary positive exponent;
zero-free minimizers give continuous ratio tests even for p<1. -/
theorem actual_weighted_stationarity_complex {n:ℕ}{p r:ℝ}(hp:0<p)(hr0:0<r)(hr1:r<1)
    (A B:Polynomial ℂ)(hAd:A.natDegree≤n)(hA0:A.eval 0=1)(hBd:B.natDegree≤n)(hB0:B.eval 0=0)
    (hmin:∀D:Polynomial ℂ,D.natDegree≤n→D.eval 0=1→diskWeightedObjective n p r A≤diskWeightedObjective n p r D)
    (hfree:∀z:ℂ,‖z‖≤1→A.eval z≠0):
    (∫x:CirclePoint,((‖A.eval (AddCircle.toCircle x:ℂ)‖^p/
      ‖1-(r:ℂ)*(AddCircle.toCircle x:ℂ)‖^((n:ℝ)*p+2):ℝ):ℂ)*
      (B.eval (AddCircle.toCircle x:ℂ)/A.eval (AddCircle.toCircle x:ℂ)) ∂circleProbability)=0:=by
  let z(x:CirclePoint):ℂ:=AddCircle.toCircle x
  let a(x:CirclePoint):ℂ:=A.eval (z x)
  let b(x:CirclePoint):ℂ:=B.eval (z x)
  let D(x:CirclePoint):ℝ:=‖1-(r:ℂ)*z x‖^((n:ℝ)*p+2)
  have hz:Continuous z:=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have ha:Continuous a:=A.continuous.comp hz
  have hb:Continuous b:=B.continuous.comp hz
  have hA(x:CirclePoint):a x≠0:=hfree _ (Circle.norm_coe _).le
  have hD(x:CirclePoint):0<D x:=Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (diskMobius_den_ne hr0 hr1 (Circle.norm_coe _).le)) _
  have hdc:Continuous D:=((continuous_const.sub (continuous_const.mul hz)).norm.rpow_const (fun _=>Or.inr (by positivity)))
  let f(x:CirclePoint):ℂ:=((‖a x‖^p/D x:ℝ):ℂ)*(b x/a x)
  have hf:Continuous f:=(Complex.continuous_ofReal.comp ((ha.norm.rpow_const (fun _=>Or.inr hp.le)).div hdc (fun x=>(hD x).ne'))).mul
    (hb.div ha hA)
  have hI:Integrable f circleProbability:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he(x:CirclePoint):f x=complexVariation p (a x) (b x)/(D x:ℂ):=by
    rw [complexVariation_eq_ratio hp]
    unfold f
    push_cast
    ring
  have hre(x:CirclePoint):(f x).re=powerVariation p (a x) (b x)/D x/p:=by
    rw [he,Complex.div_ofReal_re,complexVariation_re hp.ne']
    ring
  have him(x:CirclePoint):(f x).im= -(powerVariation p (a x) (Complex.I*b x)/D x)/p:=by
    rw [he,Complex.div_ofReal_im,complexVariation_im hp.ne']
    ring
  have hr:=actual_weighted_stationarity_real hp hr0 hr1 A B hAd hA0 hBd hB0 hmin hfree
  have hi:=actual_weighted_stationarity_real hp hr0 hr1 A (Polynomial.C Complex.I*B) hAd hA0
    ((natDegree_mul_le).trans (by simpa only [natDegree_C,zero_add] using hBd))
    (by simp [hB0]) hmin hfree
  simp only [eval_mul,eval_C] at hi
  change (∫x,f x ∂circleProbability)=0
  apply Complex.ext
  · change RCLike.re (∫x,f x ∂circleProbability)=0
    rw [←integral_re hI]
    change (∫x,(f x).re ∂circleProbability)=0
    simp_rw [hre]
    rw [integral_div]
    change (∫x,powerVariation p (a x) (b x)/D x ∂circleProbability)/p=0
    rw [show (∫x,powerVariation p (a x) (b x)/D x ∂circleProbability)=0 from hr,zero_div]
  · change RCLike.im (∫x,f x ∂circleProbability)=0
    rw [←integral_im hI]
    change (∫x,(f x).im ∂circleProbability)=0
    simp_rw [him]
    rw [integral_div,integral_neg]
    change -(∫x,powerVariation p (a x) (Complex.I*b x)/D x ∂circleProbability)/p=0
    rw [show (∫x,powerVariation p (a x) (Complex.I*b x)/D x ∂circleProbability)=0 from hi,neg_zero,zero_div]
end R552
