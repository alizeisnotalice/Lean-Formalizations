module
public import R552.ActualDiskBoundaryCalculus
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def diskRKernel (w z:ℂ):ℂ:=conj z*(diskKernel w z)^2

theorem actual_weightedCauchy_hasDerivAt {m:CirclePoint→ℝ}(hm:Continuous m){w:ℂ}(hw:‖w‖<1):
    HasDerivAt (weightedCauchy m)
      (∫x:CirclePoint,(m x:ℂ)*diskRKernel w (circleCoord x)∂circleProbability) w:=by
  let R:ℝ:=(‖w‖+1)/2
  have hR:‖w‖<R:=by dsimp[R];linarith
  have hR1:R<1:=by dsimp[R];linarith
  let S:=Metric.closedBall (0:ℂ) R
  have hwb:w∈Metric.ball (0:ℂ) R:=by simpa[Metric.mem_ball,dist_zero_right] using hR
  have hS:S∈𝓝 w:=Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hwb) Metric.ball_subset_closedBall
  have hZ:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hN(v:ℂ)(hv:v∈S):‖v‖<1:=(by simpa[S,Metric.mem_closedBall,dist_zero_right] using hv : ‖v‖≤R).trans_lt hR1
  let f(v:ℂ)(x:CirclePoint):ℂ:=(m x:ℂ)*diskKernel v (circleCoord x)
  let g(v:ℂ)(x:CirclePoint):ℂ:=(m x:ℂ)*diskRKernel v (circleCoord x)
  have hmc:=Complex.continuous_ofReal.comp hm
  have hf(v:ℂ)(hv:‖v‖<1):Continuous (f v):=hmc.mul (diskKernel_continuous_circle hv)
  have hg(v:ℂ)(hv:‖v‖<1):Continuous (g v):=
    (hmc.mul ((Complex.continuous_conj.comp hZ).mul ((diskKernel_continuous_circle hv).pow 2)))
  have hgc:ContinuousOn (Function.uncurry g) (S×ˢ(univ:Set CirclePoint)):=by
    unfold g diskRKernel diskKernel Function.uncurry
    have hU:Continuous (fun q:ℂ×CirclePoint=>conj (circleCoord q.2)):=(Complex.continuous_conj.comp hZ).comp continuous_snd
    apply ((hmc.comp continuous_snd).continuousOn.mul (hU.continuousOn.mul _))
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀
    · exact (continuous_const.sub (continuous_fst.mul hU)).continuousOn
    · intro q hq
      exact diskKernel_den_ne (hN q.1 hq.1) (Circle.norm_coe _)
  obtain ⟨C,hC⟩:=(isCompact_closedBall (0:ℂ) R |>.prod isCompact_univ).bddAbove_image hgc.norm
  have hD(v:ℂ)(hv:v∈S)(x:CirclePoint):HasDerivAt (fun u:ℂ=>f u x) (g v x) v:=by
    have hL:HasDerivAt (fun u:ℂ=>1-u*conj (circleCoord x)) (-conj (circleCoord x)) v:=
      ((hasDerivAt_const v (1:ℂ)).sub ((hasDerivAt_id v).mul_const (conj (circleCoord x)))).congr_deriv (by ring)
    have H:=(hL.inv (diskKernel_den_ne (hN v hv) (Circle.norm_coe _))).const_mul (m x:ℂ)
    convert H using 1
    · rfl
    · unfold g diskRKernel diskKernel
      rw[inv_pow]
      ring
  have H:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability) (F:=f)
    (F':=g) (bound:=fun _=>C) hS (by filter_upwards[hS] with v hv;exact (hf v (hN v hv)).aestronglyMeasurable)
    ((hf w hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg w hw).aestronglyMeasurable
    (ae_of_all _ (fun x v hv=>hC ⟨(v,x),⟨hv,mem_univ _⟩,rfl⟩))
    (integrable_const _) (ae_of_all _ (fun x v hv=>hD v hv x))).2
  exact H

theorem disk_circle_hasDerivAt(s:ℝ):
    HasDerivAt (fun t:ℝ=>(Circle.exp t:ℂ)) ((Circle.exp s:ℂ)*Complex.I) s:=by
  have hf:circleMap 0 1=(fun t:ℝ=>(Circle.exp t:ℂ)):=by
    funext t
    change circleMap 0 1 t=Complex.exp ((t:ℂ)*Complex.I)
    simp[circleMap]
  rw[←hf]
  simpa only [hf] using hasDerivAt_circleMap 0 1 s

theorem disk_conj_circle_hasDerivAt (s:ℝ):
    HasDerivAt (fun t:ℝ=>conj (Circle.exp t:ℂ)) (-Complex.I*conj (Circle.exp s:ℂ)) s:=by
  have H:=Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp s (disk_circle_hasDerivAt s).hasFDerivAt
  convert H.hasDerivAt using 1
  · rfl
  · simp[ContinuousLinearMap.toSpanSingleton_apply,Complex.conjCLE_apply,map_mul,mul_comm]

theorem diskKernel_angular_hasDerivAt {w:ℂ}(hw:‖w‖<1)(s:ℝ):
    HasDerivAt (fun t:ℝ=>diskKernel w (Circle.exp t:ℂ)) (-Complex.I*w*diskRKernel w (Circle.exp s:ℂ)) s:=by
  let z:ℂ:=Circle.exp s
  have hL:HasDerivAt (fun t:ℝ=>1-w*conj (Circle.exp t:ℂ)) (w*Complex.I*conj z) s:=
    ((hasDerivAt_const s (1:ℂ)).sub ((disk_conj_circle_hasDerivAt s).const_mul w)).congr_deriv (by dsimp[z];ring)
  have H:=hL.inv (diskKernel_den_ne hw (Circle.norm_coe (Circle.exp s)))
  convert H using 1
  · rfl
  · unfold diskRKernel diskKernel
    rw[inv_pow]
    dsimp[z]
    ring

theorem diskDensity_complex_angular_hasDerivAt {α:Multiset ℂ}{p r I:ℝ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1)(s:ℝ):
    HasDerivAt (fun t:ℝ=>(diskBoundaryDensity α p r I (Circle.exp t:ℂ):ℂ))
      (Complex.I*(diskK α p r (Circle.exp s:ℂ)-conj (diskK α p r (Circle.exp s:ℂ)))*
        (diskBoundaryDensity α p r I (Circle.exp s:ℂ):ℂ)) s:=by
  have H:=(diskK_angular_log_density α p r I hI hα hr0 hr1 s).add_const 1
  have H':HasDerivAt (fun t:ℝ=>diskBoundaryDensity α p r I (Circle.exp t:ℂ))
      (-2*(diskK α p r (Circle.exp s:ℂ)).im*diskBoundaryDensity α p r I (Circle.exp s:ℂ)) s:=by
    simpa only [sub_add_cancel] using H
  have hC:=Complex.ofRealCLM.hasFDerivAt.comp s H'.hasFDerivAt
  convert hC.hasDerivAt using 1
  · rfl
  · simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,one_smul,Complex.ofRealCLM_apply]
    apply Complex.ext <;> simp[Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- Actual integration by parts on the circle yields the radial Cauchy
derivative of the boundary density. -/
theorem actual_disk_RM_projection {α:Multiset ℂ}{p r I:ℝ}(hI:0<I)
    (hα:∀t∈α,‖t‖<1)(hr0:0<r)(hr1:r<1){w:ℂ}(hw:‖w‖<1):
    w*deriv (weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x))) w=
      ∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)*
      (diskK α p r (circleCoord x)-conj (diskK α p r (circleCoord x)))*diskKernel w (circleCoord x)∂circleProbability:=by
  let m(z:ℂ):ℝ:=diskBoundaryDensity α p r I z
  let k(z:ℂ):ℂ:=diskK α p r z
  let f(z:ℂ):ℂ:=(m z:ℂ)*diskKernel w z
  let a(z:ℂ):ℂ:=(m z:ℂ)*(k z-conj (k z))*diskKernel w z
  let b(z:ℂ):ℂ:=(m z:ℂ)*diskRKernel w z
  let g(z:ℂ):ℂ:=Complex.I*a z-Complex.I*w*b z
  have hm:ContinuousOn m (Metric.sphere 0 1):=(diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).mono Metric.sphere_subset_closedBall
  have hk:ContinuousOn k (Metric.sphere 0 1):=diskK_continuousOn hα hr0 hr1
  have hKer:ContinuousOn (diskKernel w) (Metric.sphere 0 1):=by
    unfold diskKernel
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_conj)).continuousOn.inv₀
      (fun z hz=>diskKernel_den_ne hw (mem_sphere_zero_iff_norm.mp hz))
  have ha:ContinuousOn a (Metric.sphere 0 1):=
    ((Complex.continuous_ofReal.comp_continuousOn hm).mul (hk.sub (Complex.continuous_conj.comp_continuousOn hk))).mul hKer
  have hb:ContinuousOn b (Metric.sphere 0 1):=
    (Complex.continuous_ofReal.comp_continuousOn hm).mul (Complex.continuous_conj.continuousOn.mul (hKer.pow 2))
  have hg:ContinuousOn g (Metric.sphere 0 1):=(ha.const_mul _).sub (hb.const_mul _)
  have hd(t:ℝ):HasDerivAt (fun u:ℝ=>f (Circle.exp u:ℂ)) (g (Circle.exp t:ℂ)) t:=by
    have H:=(diskDensity_complex_angular_hasDerivAt (p:=p) hI hα hr0 hr1 t).mul (diskKernel_angular_hasDerivAt hw t)
    convert H using 1
    unfold g a b m k
    ring
  have H:=actual_circle_derivative_integral_zero (f:=f) hg hd
  have hc:Continuous (fun x:CirclePoint=>circleCoord x):=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hS(x:CirclePoint):circleCoord x∈Metric.sphere (0:ℂ) 1:=mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  have hA:Integrable (fun x:CirclePoint=>a (circleCoord x)) circleProbability:=
    (ha.comp_continuous hc hS).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB:Integrable (fun x:CirclePoint=>b (circleCoord x)) circleProbability:=
    (hb.comp_continuous hc hS).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫x:CirclePoint,Complex.I*a (circleCoord x)-Complex.I*w*b (circleCoord x)∂circleProbability)=0 at H
  rw[integral_sub (hA.const_mul _) (hB.const_mul _),integral_const_mul,integral_const_mul,sub_eq_zero] at H
  have HE: w*(∫x,b (circleCoord x)∂circleProbability)=∫x,a (circleCoord x)∂circleProbability:=by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw[←mul_assoc,H]
  have hm':Continuous (fun x:CirclePoint=>m (circleCoord x)):=hm.comp_continuous hc hS
  rw[(actual_weightedCauchy_hasDerivAt hm' hw).deriv]
  exact HE
end R552
