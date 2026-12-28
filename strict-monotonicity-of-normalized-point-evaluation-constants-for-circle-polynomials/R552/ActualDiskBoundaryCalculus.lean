module
public import R552.ActualDiskBlaschkeQuotient
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate Interval

theorem actual_circle_derivative_integral_zero {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    {f g:ℂ→E}(hg:ContinuousOn g (Metric.sphere 0 1))
    (hd:∀t:ℝ,HasDerivAt (fun u:ℝ=>f (Circle.exp u:ℂ)) (g (Circle.exp t:ℂ)) t):
    (∫x:CirclePoint,g (circleCoord x)∂circleProbability)=0:=by
  have hf:circleMap 0 1=(fun t:ℝ=>(Circle.exp t:ℂ)):=by
    funext t
    change circleMap 0 1 t=Complex.exp ((t:ℂ)*Complex.I)
    simp[circleMap]
  have hcont:Continuous (fun t:ℝ=>g (Circle.exp t:ℂ)):=
    hg.comp_continuous (continuous_induced_dom.comp Circle.exp.continuous)
      (fun t=>mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
  rw[←actual_circleAverage_haar g,Real.circleAverage_def,hf]
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hd t) (hcont.intervalIntegrable (0:ℝ) (2*Real.pi))
  rw[H,Circle.exp_two_pi,Circle.exp_zero,sub_self,smul_zero]

theorem diskK_continuousOn {α:Multiset ℂ}{p r:ℝ}(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    ContinuousOn (diskK α p r) (Metric.sphere 0 1):=by
  obtain ⟨K,hK,hEq⟩:=diskK_rational_analytic (p:=p) hα hr0 hr1
  apply (hK.continuousOn.mono Metric.sphere_subset_closedBall).congr
  intro z hz
  exact (hEq z (mem_sphere_zero_iff_norm.mp hz).le).symm

theorem actual_disk_im_mean_zero {α:Multiset ℂ}{p r I:ℝ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1):
    (∫x:CirclePoint,(diskK α p r (circleCoord x)).im*diskBoundaryDensity α p r I (circleCoord x)∂circleProbability)=0:=by
  let f(z:ℂ):ℝ:=diskBoundaryDensity α p r I z-1
  let g(z:ℂ):ℝ:=(-2)*(diskK α p r z).im*diskBoundaryDensity α p r I z
  have hc:ContinuousOn g (Metric.sphere 0 1):=
    (Complex.continuous_im.comp_continuousOn (diskK_continuousOn hα hr0 hr1)).const_mul (-2) |>.mul
      ((diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).mono Metric.sphere_subset_closedBall)
  have H:=actual_circle_derivative_integral_zero (f:=f) (g:=g) hc (diskK_angular_log_density α p r I hI hα hr0 hr1)
  change (∫x,(-2:ℝ)*(diskK α p r (circleCoord x)).im*diskBoundaryDensity α p r I (circleCoord x)∂circleProbability)=0 at H
  simp_rw [mul_assoc] at H
  rw[integral_const_mul,mul_eq_zero_iff_left (by norm_num:(-2:ℝ)≠0)] at H
  exact H

lemma diskH_multiset_continuous_circle {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1):
    Continuous (fun x:CirclePoint=>(α.map fun t=>diskH t (circleCoord x)).sum):=by
  induction α using Multiset.induction_on with
  | empty=>simpa using (continuous_const:Continuous (fun _:CirclePoint=>(0:ℂ)))
  | cons t α ih=>
    simp only[Multiset.map_cons,Multiset.sum_cons]
    exact (diskH_continuous_circle (hα t (Multiset.mem_cons_self _ _))).add (ih (fun z hz=>hα z (Multiset.mem_cons_of_mem hz)))

lemma diskH_multiset_integral {α:Multiset ℂ}(hα:∀t∈α,‖t‖<1){m:CirclePoint→ℝ}(hm:Continuous m):
    (∫x:CirclePoint,(m x:ℂ)*(α.map fun t=>diskH t (circleCoord x)).sum∂circleProbability)=
      (α.map fun t=>∫x:CirclePoint,(m x:ℂ)*diskH t (circleCoord x)∂circleProbability).sum:=by
  induction α using Multiset.induction_on with
  | empty=>simp
  | cons t α ih=>
    have ht:=hα t (Multiset.mem_cons_self _ _)
    have htail:∀u∈α,‖u‖<1:=fun u hu=>hα u (Multiset.mem_cons_of_mem hu)
    have hmc:=Complex.continuous_ofReal.comp hm
    have hI:Integrable (fun x:CirclePoint=>(m x:ℂ)*diskH t (circleCoord x)) circleProbability:=
      (hmc.mul (diskH_continuous_circle ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hJ:Integrable (fun x:CirclePoint=>(m x:ℂ)*(α.map fun u=>diskH u (circleCoord x)).sum) circleProbability:=
      (hmc.mul (diskH_multiset_continuous_circle htail)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw[Multiset.map_cons,Multiset.sum_cons,mul_add,integral_add hI hJ,ih htail]

/-- The actual stationary Cauchy moments make δ real, with no assumed
Fourier-series identity or uniqueness of the minimizer. -/
theorem actual_disk_delta_real {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}
    (hp:0<p)(hI:0<I)(hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hEq:∀w:ℂ,‖w‖<1→M w=weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x)) w)
    (hMt:∀t∈α,M t=1):
    (M (r:ℂ)-1).im=0 :=by
  let m(x:CirclePoint):ℝ:=diskBoundaryDensity α p r I (circleCoord x)
  have hm:Continuous m:=(diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous
    (continuous_induced_dom.comp AddCircle.continuous_toCircle)
    (fun x=>by rw[Metric.mem_closedBall,dist_zero_right,Circle.norm_coe])
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hS:(∫x:CirclePoint,(m x:ℂ)*(α.map fun t=>diskH t (circleCoord x)).sum∂circleProbability)=0:=by
    rw[diskH_multiset_integral hα hm]
    have hZ(t:ℂ)(ht:t∈α):(∫x:CirclePoint,(m x:ℂ)*diskH t (circleCoord x)∂circleProbability)=0:=by
      rw[diskH_mean hm (hα t ht) hMass,←hEq t (hα t ht),hMt t ht,sub_self,map_zero]
    rw[Multiset.map_congr rfl hZ]
    simp
  let b:ℝ:=1+(α.card:ℝ)*p/2
  have hb:0<b:=by dsimp[b];positivity
  have hK:Continuous (fun x:CirclePoint=>diskK α p r (circleCoord x)):=
    (diskK_continuousOn hα hr0 hr1).comp_continuous (continuous_induced_dom.comp AddCircle.continuous_toCircle)
      (fun x=>mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _))
  have hI':Integrable (fun x:CirclePoint=>(m x:ℂ)*diskK α p r (circleCoord x)) circleProbability:=
    ((Complex.continuous_ofReal.comp hm).mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSInt:Integrable (fun x:CirclePoint=>(m x:ℂ)*(α.map fun t=>diskH t (circleCoord x)).sum) circleProbability:=
    ((Complex.continuous_ofReal.comp hm).mul (diskH_multiset_continuous_circle hα)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRInt:Integrable (fun x:CirclePoint=>(m x:ℂ)*diskH (r:ℂ) (circleCoord x)) circleProbability:=
    ((Complex.continuous_ofReal.comp hm).mul (diskH_continuous_circle hr)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt:(∫x:CirclePoint,(m x:ℂ)*diskK α p r (circleCoord x)∂circleProbability)=(b:ℂ)*conj (M (r:ℂ)-1):=by
    calc
      _=∫x:CirclePoint,-((p/2:ℝ):ℂ)*((m x:ℂ)*(α.map fun t=>diskH t (circleCoord x)).sum)+
            (b:ℂ)*((m x:ℂ)*diskH (r:ℂ) (circleCoord x))∂circleProbability:=by
        apply integral_congr_ae
        filter_upwards with x
        rw[diskK_factor_formula]
        dsimp[b]
        ring
      _=_:=by rw[integral_add (hSInt.const_mul _) (hRInt.const_mul _),integral_const_mul,integral_const_mul,hS,
        mul_zero,zero_add,diskH_mean hm hr hMass,←hEq _ hr]
  have H:=congrArg Complex.im hInt
  rw[show (∫x:CirclePoint,(m x:ℂ)*diskK α p r (circleCoord x)∂circleProbability).im=
    ∫x:CirclePoint,((m x:ℂ)*diskK α p r (circleCoord x)).im∂circleProbability from (integral_im hI').symm] at H
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.conj_im] at H
  have hZ:=actual_disk_im_mean_zero (p:=p) hI hα hr0 hr1
  have he:(∫x:CirclePoint,m x*(diskK α p r (circleCoord x)).im∂circleProbability)=0:=by simpa[m,mul_comm] using hZ
  rw[he] at H
  exact (mul_eq_zero.mp H.symm).resolve_left hb.ne' |> neg_eq_zero.mp
end R552
