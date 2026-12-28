module
public import R552.ActualDiskDNAnyDelta
public import R552.ActualRadialFactorDerivative
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate
theorem radialFactor_hasDerivAt_interior {p : ℝ} {z : ℂ} (hz : ‖z‖=1) 
    {t : ℝ} (ht : 0<t)(ht1:t<1) :
    HasDerivAt (fun s : ℝ => ‖1-(s:ℂ)*z‖^p) (radialFactorDeriv p z t) t := by
  have hpos : 0<‖1-(t:ℂ)*z‖ := norm_pos_iff.mpr (diskMobius_den_ne ht ht1 hz.le)
  have hpoly : HasDerivAt (fun s : ℝ => 1+s^2-2*s*z.re) (2*t-2*z.re) t := by
    have hp2 : HasDerivAt (fun s:ℝ=>s^2) (2*t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · funext s; simp [Pi.pow_apply]
      · norm_num
    have hp3 : HasDerivAt (fun s:ℝ=>2*s*z.re) (2*z.re) t := by
      simpa using (((hasDerivAt_id t).const_mul 2).mul_const z.re)
    convert ((hasDerivAt_const t 1).add hp2).sub hp3 using 1 <;> ring
  have hpp : 0<1+t^2-2*t*z.re := by rw [←radialFactor_sq_expand hz]; positivity
  have hD := (Real.hasDerivAt_rpow_const (p:=p/2) (x:=1+t^2-2*t*z.re) (Or.inl hpp.ne')).comp t hpoly
  have he (s : ℝ) : (1+s^2-2*s*z.re)^(p/2)=‖1-(s:ℂ)*z‖^p := by
    rw [←radialFactor_sq_expand hz,←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hD' := hD.congr_of_eventuallyEq (Eventually.of_forall fun s => (he s).symm)
  rw [←radialFactor_sq_expand hz] at hD'
  have he2 : (‖1-(t:ℂ)*z‖^2)^(p/2-1)=‖1-(t:ℂ)*z‖^(p-2) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [he2] at hD'
  convert hD' using 1 <;> unfold radialFactorDeriv <;> ring


theorem diskH_re_radial {s:ℝ}{z:ℂ}(hs:0<s)(hs1:s<1)(hz:‖z‖=1):
    (diskH (s:ℂ) z).re=s*(z.re-s)/‖1-(s:ℂ)*z‖^2:=by
  have hU:z.re^2+z.im^2=1:=by
    have H:=congrArg (fun r:ℝ=>r^2) hz
    rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at H
    norm_num at H
    nlinarith
  unfold diskH
  rw[Complex.conj_ofReal,Complex.div_re,Complex.normSq_eq_norm_sq]
  simp only[Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,sub_zero,zero_add]
  rw[←add_div]
  apply congrArg (fun u:ℝ=>u/‖1-(s:ℂ)*z‖^2)
  linear_combination -s^2*hU

def diskWeightedRadialDerivative (n:ℕ)(p:ℝ)(A:Polynomial ℂ)(s:ℝ)(z:ℂ):ℝ:=
  ‖A.eval z‖^p * (-((n:ℝ)*p+2))*(s-z.re)*‖1-(s:ℂ)*z‖^(-((n:ℝ)*p+2)-2)

theorem diskWeightedRadialDerivative_formula {n:ℕ}{p s:ℝ}(hp:0<p)(hs:0<s)(hs1:s<1)
    (A:Polynomial ℂ){z:ℂ}(hz:‖z‖=1):
    diskWeightedRadialDerivative n p A s z=(((n:ℝ)*p+2)/s)*(diskH (s:ℂ) z).re*
      (‖A.eval z‖^p/‖1-(s:ℂ)*z‖^((n:ℝ)*p+2)):=by
  let D:=‖1-(s:ℂ)*z‖
  let e:ℝ:=(n:ℝ)*p+2
  have hD:0<D:=norm_pos_iff.mpr (diskMobius_den_ne hs hs1 hz.le)
  unfold diskWeightedRadialDerivative
  rw[diskH_re_radial hs hs1 hz]
  change ‖A.eval z‖^p*(-e)*(s-z.re)*D^(-e-2)=e/s*(s*(z.re-s)/D^2)*(‖A.eval z‖^p/D^e)
  rw[show -e-2= -e+(-2) by ring,Real.rpow_add hD,Real.rpow_neg hD.le,Real.rpow_neg hD.le,
    Real.rpow_two]
  field_simp [hs.ne',hD.ne',(Real.rpow_pos_of_pos hD e).ne']
  ring

theorem actual_weightedObjective_hasDerivAt {n:ℕ}{p r:ℝ}(hp:0<p)(hr0:0<r)(hr1:r<1)(A:Polynomial ℂ):
    HasDerivAt (fun s:ℝ=>diskWeightedObjective n p s A)
      (∫x:CirclePoint,diskWeightedRadialDerivative n p A r (circleCoord x)∂circleProbability) r:=by
  let a:ℝ:=r/2
  let b:ℝ:=(1+r)/2
  let J:=Icc a b
  have ha:0<a:=by dsimp[a];positivity
  have hb:b<1:=by dsimp[b];linarith
  have hJ:J∈𝓝 r:=Icc_mem_nhds (by dsimp[a];linarith) (by dsimp[b];linarith)
  let z(x:CirclePoint):ℂ:=circleCoord x
  let f(s:ℝ)(x:CirclePoint):ℝ:=‖A.eval (z x)‖^p*‖1-(s:ℂ)*z x‖^(-((n:ℝ)*p+2))
  let g(s:ℝ)(x:CirclePoint):ℝ:=diskWeightedRadialDerivative n p A s (z x)
  have hz:Continuous z:=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hU(x:CirclePoint):‖z x‖=1:=Circle.norm_coe _
  have hDen(s:ℝ)(hs:s∈J)(x:CirclePoint):0<‖1-(s:ℂ)*z x‖:=norm_pos_iff.mpr
    (diskMobius_den_ne (ha.trans_le hs.1) (hs.2.trans_lt hb) (hU x).le)
  have hNorm:Continuous (fun q:ℝ×CirclePoint=>‖1-(q.1:ℂ)*z q.2‖):=
    (continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul (hz.comp continuous_snd))).norm
  have hP:Continuous (fun q:ℝ×CirclePoint=>‖A.eval (z q.2)‖^p):=
    ((A.continuous.comp hz).norm.rpow_const (fun _=>Or.inr hp.le)).comp continuous_snd
  have hFc:ContinuousOn (Function.uncurry f) (J×ˢ(univ:Set CirclePoint)):=hP.continuousOn.mul
    (hNorm.continuousOn.rpow_const (fun q hq=>Or.inl (hDen q.1 hq.1 q.2).ne'))
  have hGc:ContinuousOn (Function.uncurry g) (J×ˢ(univ:Set CirclePoint)):=by
    unfold g diskWeightedRadialDerivative Function.uncurry
    apply ((hP.continuousOn.mul continuousOn_const).mul ((continuous_fst.sub ((Complex.continuous_re.comp hz).comp continuous_snd)).continuousOn)).mul
    exact hNorm.continuousOn.rpow_const (fun q hq=>Or.inl (hDen q.1 hq.1 q.2).ne')
  obtain ⟨C,hC⟩:=(isCompact_Icc.prod (isCompact_univ: IsCompact (univ:Set CirclePoint))).bddAbove_image hGc.norm
  have hf(s:ℝ)(hs:s∈J):Continuous (f s):=hFc.comp_continuous (continuous_const.prodMk continuous_id) (fun x=>⟨hs,mem_univ _⟩)
  have hg(s:ℝ)(hs:s∈J):Continuous (g s):=hGc.comp_continuous (continuous_const.prodMk continuous_id) (fun x=>⟨hs,mem_univ _⟩)
  have hD(s:ℝ)(hs:s∈J)(x:CirclePoint):HasDerivAt (fun t:ℝ=>f t x) (g s x) s:=by
    have H:= (radialFactor_hasDerivAt_interior (p:=-((n:ℝ)*p+2)) (hU x) (ha.trans_le hs.1) (hs.2.trans_lt hb)).const_mul (‖A.eval (z x)‖^p)
    convert H using 1
    unfold g diskWeightedRadialDerivative radialFactorDeriv
    ring
  have hrJ:r∈J:=mem_of_mem_nhds hJ
  have H:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability) (F:=f) (F':=g) (bound:=fun _=>C) hJ
    (by filter_upwards[hJ] with s hs;exact (hf s hs).aestronglyMeasurable)
    ((hf r hrJ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg r hrJ).aestronglyMeasurable
    (ae_of_all _ (fun x s hs=>hC ⟨(s,x),⟨hs,mem_univ _⟩,rfl⟩))
    (integrable_const _) (ae_of_all _ (fun x s hs=>hD s hs x))).2
  apply H.congr_of_eventuallyEq
  filter_upwards with s
  unfold diskWeightedObjective
  apply integral_congr_ae
  filter_upwards with x
  unfold f
  rw[Real.rpow_neg (norm_nonneg _),div_eq_mul_inv]

/-- Actual frozen minimizer derivative; equality with the normalized
Cauchy transform's real δ follows from the genuine density. -/
theorem actual_weightedObjective_derivative_delta {n:ℕ}{p r I:ℝ}{α:Multiset ℂ}{A:Polynomial ℂ}
    (hp:0<p)(hr0:0<r)(hr1:r<1)(hI:0<I)(hcard:α.card=n)(hα:∀t∈α,‖t‖<1)
    (hfac:∀w:ℂ,A.eval w=(α.map fun t=>1-conj t*w).prod)
    (hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1)
    {M:ℂ→ℂ}(hEq:∀w:ℂ,‖w‖<1→M w=weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x)) w)
    {δ:ℝ}(hδ:M (r:ℂ)-1=(δ:ℂ)):
    HasDerivAt (fun s:ℝ=>diskWeightedObjective n p s A) ((((n:ℝ)*p+2)/r)*I*δ) r:=by
  let m(x:CirclePoint):ℝ:=diskBoundaryDensity α p r I (circleCoord x)
  have hm:Continuous m:=(diskBoundaryDensity_continuousOn α p r I hα hr0 hr1).comp_continuous
    (continuous_induced_dom.comp AddCircle.continuous_toCircle) (fun x=>by rw[Metric.mem_closedBall,dist_zero_right,Circle.norm_coe])
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hK:Continuous (fun x:CirclePoint=>diskH (r:ℂ) (circleCoord x)):=diskH_continuous_circle hr
  have hInt:Integrable (fun x:CirclePoint=>(m x:ℂ)*diskH (r:ℂ) (circleCoord x)) circleProbability:=
    ((Complex.continuous_ofReal.comp hm).mul hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hC:=diskH_mean hm hr hMass
  rw[←hEq _ hr,hδ,Complex.conj_ofReal] at hC
  have H:=congrArg Complex.re hC
  rw[show (∫x:CirclePoint,(m x:ℂ)*diskH (r:ℂ) (circleCoord x)∂circleProbability).re=
      ∫x:CirclePoint,((m x:ℂ)*diskH (r:ℂ) (circleCoord x)).re∂circleProbability from (integral_re hInt).symm] at H
  simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hdens(x:CirclePoint):‖A.eval (circleCoord x)‖^p/‖1-(r:ℂ)*circleCoord x‖^((n:ℝ)*p+2)=I*m x:=by
    unfold m diskBoundaryDensity
    have hz:‖circleCoord x‖=1:=Circle.norm_coe _
    rw[diskAnalyticPower_norm_sq α p r hcard hfac (fun t ht=>by rw[hz,mul_one];exact hα t ht)
      (by rw[hz,mul_one,abs_of_pos hr0];exact hr1),show 2+(n:ℝ)*p=(n:ℝ)*p+2 by ring]
    field_simp[hI.ne']
  refine (actual_weightedObjective_hasDerivAt hp hr0 hr1 A).congr_deriv ?_
  calc
    _=∫x:CirclePoint,((((n:ℝ)*p+2)/r)*I)*(m x*(diskH (r:ℂ) (circleCoord x)).re)∂circleProbability:=by
      apply integral_congr_ae
      filter_upwards with x
      rw[diskWeightedRadialDerivative_formula hp hr0 hr1 A (Circle.norm_coe _),hdens]
      ring
    _=_:=by rw[integral_const_mul,H]
end R552
