module
public import R552.ActualDiskExtendedTransform
public import R552.ActualDiskPoissonLimit
public import R552.ActualDiskCauchyAlgebra
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal ComplexConjugate
/-- The genuine Haar Cauchy transform agrees with the normalized Herglotz transform. -/
theorem diskCauchyTransform_eq_weightedCauchy {α:Multiset ℂ}{p r I:ℝ}
    (hMass:(∫ x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){w:ℂ}(hw:‖w‖<1):
    diskCauchyTransform α p r I w=weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x)) w:=by
  let m(x:CirclePoint):ℂ:=(diskBoundaryDensity α p r I (circleCoord x):ℂ)
  let f(x:CirclePoint):ℂ:=herglotzRieszKernel 0 w (circleCoord x)*m x
  have hm:Continuous m:=Complex.continuous_ofReal.comp
    ((diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous (continuous_induced_dom.comp AddCircle.continuous_toCircle)
      (fun t=>by rw[Metric.mem_closedBall,dist_zero_right,Circle.norm_coe]))
  have hden(x:CirclePoint):circleCoord x-w≠0:=by
    intro h
    have H:‖circleCoord x‖=1:=Circle.norm_coe (AddCircle.toCircle x)
    rw[sub_eq_zero.mp h] at H
    linarith
  have hK:Continuous (fun x:CirclePoint=>herglotzRieszKernel 0 w (circleCoord x)):=by
    simp only [herglotzRieszKernel_def,sub_zero]
    have hC:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
    exact (hC.add continuous_const).div (hC.sub continuous_const) hden
  have hf:Continuous f:=hK.mul hm
  have hmi:Integrable m circleProbability:=hm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi:Integrable f circleProbability:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he(x:CirclePoint):m x*diskKernel w (circleCoord x)=(m x+f x)/2:=by
    have hU:circleCoord x*conj (circleCoord x)=1:=by
      rw[Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe];norm_num
    unfold diskKernel f
    simp only [herglotzRieszKernel_def,sub_zero]
    field_simp [diskKernel_den_ne hw (Circle.norm_coe _),hden x]
    linear_combination 2*m x*w*hU
  unfold diskCauchyTransform diskBoundaryHerglotz weightedCauchy
  rw [actual_circleAverage_haar]
  change (1+∫x,f x ∂circleProbability)/2=∫x,m x*diskKernel w (circleCoord x) ∂circleProbability
  simp_rw[he]
  rw[integral_div,integral_add hmi hfi]
  change (1+∫x,f x ∂circleProbability)/2=( (∫x,m x ∂circleProbability)+∫x,f x ∂circleProbability)/2
  rw [show (∫x,m x ∂circleProbability)=1 from hMass]

/-- Exact boundary real part of the true analytic extension, recovered from
the proved radial Poisson limit. -/
theorem actual_disk_extended_transform_boundary {α:Multiset ℂ}{p r I:ℝ}{M:ℂ→ℂ}
    (hMass:(∫ x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)
    (hM:AnalyticOnNhd ℂ M (Metric.closedBall 0 1))
    (hEq:∀w:ℂ,‖w‖<1→M w=diskCauchyTransform α p r I w):
    M 0=1 ∧ ∀z:ℂ,‖z‖=1→2*(M z).re=1+diskBoundaryDensity α p r I z:=by
  constructor
  · rw[hEq 0 (by simp),diskCauchyTransform_eq_weightedCauchy hMass hα hr0 hr1 (by simp),weightedCauchy_zero]
    exact hMass
  intro z hz
  have hzC:z∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right,hz]
  let m:=diskBoundaryDensity α p r I
  have hc:=diskBoundaryDensity_continuousOn α p r I hα hr0 hr1
  have hL:=actual_disk_poisson_radial_limit (hc.mono Metric.sphere_subset_closedBall) hz
  have hcont:Continuous (fun s:ℝ=>(s:ℂ)*z):=Complex.continuous_ofReal.mul continuous_const
  have hT:Tendsto (fun s:ℝ=>(s:ℂ)*z) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 z):=by
    simpa using hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[Ioo (0:ℝ) 1] 1≤𝓝 1)
  have hF:Tendsto (fun s:ℝ=>2*(M ((s:ℂ)*z)).re-1) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (2*(M z).re-1)):=
    (((Complex.continuous_re.continuousAt.tendsto.comp ((hM z hzC).continuousAt.tendsto.comp hT)).const_mul 2).sub_const 1)
  have hN:NeBot (𝓝[Ioo (0:ℝ) 1] 1):=by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw[closure_Ioo (by norm_num:(0:ℝ)≠1)]
    exact ⟨zero_le_one,le_rfl⟩
  have he: (fun s:ℝ=>2*(M ((s:ℂ)*z)).re-1) =ᶠ[𝓝[Ioo (0:ℝ) 1] 1]
      fun s=>∫ x:CirclePoint,poissonKernel 0 ((s:ℂ)*z) (circleCoord x)*m (circleCoord x)∂circleProbability:=by
    filter_upwards[self_mem_nhdsWithin] with s hs
    have hsW:‖(s:ℂ)*z‖<1:=by rw[norm_mul,hz,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs.1];exact hs.2
    rw[hEq _ hsW,diskCauchyTransform,diskBoundaryHerglotz,Complex.div_ofNat_re,Complex.add_re,Complex.one_re,actual_circleAverage_haar]
    let f(x:CirclePoint):ℂ:=herglotzRieszKernel 0 ((s:ℂ)*z) (circleCoord x)*(m (circleCoord x):ℂ)
    have hK:Continuous (fun x:CirclePoint=>herglotzRieszKernel 0 ((s:ℂ)*z) (circleCoord x)):=by
      simp only[herglotzRieszKernel_def,sub_zero]
      have hC:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
      exact (hC.add continuous_const).div (hC.sub continuous_const) (fun x h=>by
        have H:‖circleCoord x‖=1:=Circle.norm_coe (AddCircle.toCircle x)
        rw[sub_eq_zero.mp h] at H;linarith)
    have hm:Continuous (fun x:CirclePoint=>m (circleCoord x)):=hc.comp_continuous
      (continuous_induced_dom.comp AddCircle.continuous_toCircle)
      (fun x=>by rw[Metric.mem_closedBall,dist_zero_right,Circle.norm_coe])
    have hi:Integrable f circleProbability:=(hK.mul (Complex.continuous_ofReal.comp hm)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change 2*((1+(∫x,f x∂circleProbability).re)/2)-1=_
    rw[show (∫x,f x∂circleProbability).re=∫x,(f x).re∂circleProbability from (integral_re hi).symm]
    ring_nf
    apply integral_congr_ae
    filter_upwards with x
    simp [f,poissonKernel_eq_re_herglotzRieszKernel,Complex.mul_re]
  letI := hN
  have H:=tendsto_nhds_unique (hF.congr' he) hL
  change 2*(M z).re-1=m z at H
  linarith
end R552
