module
public import R552.ActualDiskCauchyOrder
public import R552.ActualDiskPeriodicRolle
public import R552.ActualDiskDNInequality
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def diskFactorLogDerivative (α:Multiset ℂ)(z:ℂ):ℂ:=(α.map fun t=>(-conj t)/(1-conj t*z)).sum
def diskKDerivative (α:Multiset ℂ)(p r:ℝ)(z:ℂ):ℂ:=
  ((p/2:ℝ):ℂ)*diskFactorLogDerivative α z+((1+(α.card:ℝ)*p/2:ℝ):ℂ)*((r:ℂ)/(1-(r:ℂ)*z))
def diskK (α:Multiset ℂ)(p r:ℝ)(z:ℂ):ℂ:=z*diskKDerivative α p r z

theorem diskFactorLog_hasDerivAt (α:Multiset ℂ) {z:ℂ}(hα:∀t∈α,‖t‖*‖z‖<1):
    HasDerivAt (diskFactorLog α) (diskFactorLogDerivative α z) z:=by
  induction α using Multiset.induction_on with
  | empty =>
    rw[show diskFactorLog 0=(fun _:ℂ=>(0:ℂ)) by funext w;simp[diskFactorLog]]
    simpa [diskFactorLogDerivative] using (hasDerivAt_const z (0:ℂ))
  | cons t α ih =>
    have ht:=hα t (Multiset.mem_cons_self _ _)
    have htail:∀s∈α,‖s‖*‖z‖<1:=fun s hs=>hα s (Multiset.mem_cons_of_mem hs)
    have hlin:HasDerivAt (fun w:ℂ=>1-conj t*w) (-conj t) z:=
      (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (conj t)) |>.congr_deriv (by ring)
    have H:HasDerivAt (fun w:ℂ=>Complex.log (1-conj t*w)) ((-conj t)/(1-conj t*z)) z:=by
      have hlog:HasDerivAt Complex.log (1-conj t*z)⁻¹ (1-conj t*z):=Complex.hasDerivAt_log (diskFactor_slit ht)
      simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using hlog.comp z hlin
    rw[show diskFactorLog (t::ₘα)=(fun z:ℂ=>Complex.log (1-conj t*z))+diskFactorLog α by funext w;simp[diskFactorLog]]
    simpa only [diskFactorLogDerivative,Multiset.map_cons,Multiset.sum_cons] using H.add (ih htail)

theorem diskAnalyticLog_hasDerivAt (α:Multiset ℂ)(p r:ℝ){z:ℂ}
    (hα:∀t∈α,‖t‖*‖z‖<1)(hr:|r| * ‖z‖<1):
    HasDerivAt (diskAnalyticLog α p r) (diskKDerivative α p r z) z:=by
  have hlin:HasDerivAt (fun w:ℂ=>1-(r:ℂ)*w) (-(r:ℂ)) z:=
    (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (r:ℂ)) |>.congr_deriv (by ring)
  have hslit:1-(r:ℂ)*z∈Complex.slitPlane:=by
    have H:=diskFactor_slit (t:=(r:ℂ)) (w:=z) (by simpa using hr)
    simpa using H
  have H:HasDerivAt (fun w:ℂ=>Complex.log (1-(r:ℂ)*w)) (-(r:ℂ)/(1-(r:ℂ)*z)) z:=by
    have hlog:HasDerivAt Complex.log (1-(r:ℂ)*z)⁻¹ (1-(r:ℂ)*z):=Complex.hasDerivAt_log hslit
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using hlog.comp z hlin
  unfold diskAnalyticLog diskKDerivative
  exact (((diskFactorLog_hasDerivAt α hα).const_mul _).sub (H.const_mul _)).congr_deriv (by ring)

theorem diskAnalyticPower_hasDerivAt (α:Multiset ℂ)(p r:ℝ){z:ℂ}
    (hα:∀t∈α,‖t‖*‖z‖<1)(hr:|r| * ‖z‖<1):
    HasDerivAt (diskAnalyticPower α p r) (diskAnalyticPower α p r z*diskKDerivative α p r z) z:=
  (diskAnalyticLog_hasDerivAt α p r hα hr).cexp

theorem diskK_factor_formula (α:Multiset ℂ)(p r:ℝ)(z:ℂ):
    diskK α p r z= -((p/2:ℝ):ℂ)*(α.map fun t=>diskH t z).sum+
      ((1+(α.card:ℝ)*p/2:ℝ):ℂ)*diskH (r:ℂ) z:=by
  have H: z*diskFactorLogDerivative α z= -(α.map fun t=>diskH t z).sum:=by
    induction α using Multiset.induction_on with
    | empty => simp[diskFactorLogDerivative]
    | cons a α ih=>
      simp only[diskFactorLogDerivative,Multiset.map_cons,Multiset.sum_cons,mul_add,neg_add_rev] at *
      rw[ih]
      unfold diskH
      ring
  unfold diskK diskKDerivative
  calc
    _=((p/2:ℝ):ℂ)*(z*diskFactorLogDerivative α z)+
        ((1+(α.card:ℝ)*p/2:ℝ):ℂ)*(z*((r:ℂ)/(1-(r:ℂ)*z))):=by ring
    _=_:=by rw[H];simp [diskH,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem diskFactorLogDerivative_eq_poly (α:Multiset ℂ){z:ℂ}(hα:∀t∈α,‖t‖*‖z‖<1):
    diskFactorLogDerivative α z=(diskFactorPolynomial α).derivative.eval z/(diskFactorPolynomial α).eval z:=by
  induction α using Multiset.induction_on with
  | empty=>simp[diskFactorLogDerivative,diskFactorPolynomial]
  | cons t α ih=>
    have ht:‖t‖*‖z‖<1:=hα t (Multiset.mem_cons_self _ _)
    have htail:∀s∈α,‖s‖*‖z‖<1:=fun s hs=>hα s (Multiset.mem_cons_of_mem hs)
    have hn:1-conj t*z≠0:=fun h=>by have H:=diskFactor_re_pos ht;rw[h,Complex.zero_re] at H;linarith
    have hP:(diskFactorPolynomial α).eval z≠0:=by
      rw[diskFactorPolynomial_eval]
      apply Multiset.prod_ne_zero
      intro h
      obtain ⟨s,hs,he⟩:=Multiset.mem_map.mp h
      have H:=diskFactor_re_pos (htail s hs)
      rw[he,Complex.zero_re] at H
      linarith
    rw[show diskFactorPolynomial (t::ₘα)=(1-Polynomial.C (conj t)*X)*diskFactorPolynomial α by simp[diskFactorPolynomial]]
    simp only [diskFactorLogDerivative,Multiset.map_cons,Multiset.sum_cons] at *
    rw[ih htail]
    simp only [derivative_mul,derivative_sub,derivative_one,derivative_C,derivative_X,mul_zero,zero_add,mul_one,zero_sub,eval_add,eval_mul,eval_sub,eval_one,eval_C,eval_X,eval_neg,eval_zero,mul_zero,zero_add]
    field_simp [hn,hP] <;> ring

theorem diskK_angular_log_density (α:Multiset ℂ)(p r I:ℝ)(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)(s:ℝ):
    HasDerivAt (fun t:ℝ=>diskBoundaryDensity α p r I (Circle.exp t:ℂ)-1)
      ((-2*(diskK α p r (Circle.exp s:ℂ)).im)*diskBoundaryDensity α p r I (Circle.exp s:ℂ)) s:=by
  let z:ℂ:=Circle.exp s
  have hz:‖z‖=1:=Circle.norm_coe _
  have hL:=diskAnalyticLog_hasDerivAt α p r (z:=z) (fun t ht=>by rw[hz,mul_one];exact hα t ht)
     (by rw[hz,mul_one,abs_of_pos hr0];exact hr1)
  have hC:HasDerivAt (fun t:ℝ=>(Circle.exp t:ℂ)) (z*Complex.I) s:=by
    have hf:circleMap 0 1=(fun t:ℝ=>(Circle.exp t:ℂ)):=by
      funext t
      change circleMap 0 1 t=Complex.exp ((t:ℂ)*Complex.I)
      simp [circleMap]
    rw [←hf]
    simpa only [hf,z] using (hasDerivAt_circleMap 0 1 s)
  have H:HasDerivAt (fun t:ℝ=>diskAnalyticLog α p r (Circle.exp t:ℂ))
      (Complex.I*diskK α p r z) s:=by
    have H0:=(hL.comp_hasFDerivAt s hC.hasFDerivAt).hasDerivAt
    convert H0 using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,diskK,smul_eq_mul];ring
  have hRe:HasDerivAt (fun t:ℝ=>(diskAnalyticLog α p r (Circle.exp t:ℂ)).re)
      (-(diskK α p r z).im) s:=by
    have H' := Complex.reCLM.hasFDerivAt.comp s H.hasFDerivAt
    convert H'.hasDerivAt using 1
    · rfl
    · simp [ContinuousLinearMap.toSpanSingleton_apply,Complex.mul_re]
  have hE:=((hRe.const_mul 2).exp.div_const I).sub_const 1
  have hnorm(t:ℝ):diskBoundaryDensity α p r I (Circle.exp t:ℂ)=
      Real.exp (2*(diskAnalyticLog α p r (Circle.exp t:ℂ)).re)/I:=by
    unfold diskBoundaryDensity diskAnalyticPower
    rw[Complex.norm_exp,←Real.exp_nat_mul]
    norm_num
  simp_rw [hnorm]
  exact hE.congr_deriv (by simp only [z,hnorm];ring)
end R552
