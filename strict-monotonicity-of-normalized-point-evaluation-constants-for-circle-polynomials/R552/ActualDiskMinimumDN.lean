module
public import R552.ActualDiskRadialObjective
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- Literal minimizer of the physical weighted disk problem. All analytic
data and actual Cauchy stationary identities are produced from the given
minimizer, not additional hypotheses on the boundary equation. -/
theorem actual_disk_minimum_DN {n:ℕ}(hn:0<n){p r:ℝ}(hp:0<p)(hr0:0<r)(hr1:r<1)
    (A:Polynomial ℂ)(hAd:A.natDegree≤n)(hA0:A.eval 0=1)
    (hA:diskWeightedObjective n p r A=diskWeightedMinimum n p r)
    (hmin:∀D:Polynomial ℂ,D.natDegree≤n→D.eval 0=1→diskWeightedObjective n p r A≤diskWeightedObjective n p r D):
    ∃δ:ℝ,HasDerivAt (fun s:ℝ=>diskWeightedObjective n p s A)
        ((((n:ℝ)*p+2)/r)*diskWeightedMinimum n p r*δ) r ∧
      (2<p→1+δ<diskWeightedMinimum n p r) ∧
      (p<2→diskWeightedMinimum n p r<1+δ):=by
  classical
  let I:=diskWeightedMinimum n p r
  have hI:0<I:=inv_pos.mpr (mul_pos (by nlinarith) (pointEvaluation_pos hp _))
  have hfree:=actual_weightedDisk_rootfree hp hr0 hr1 A hAd hA0 hA
  obtain ⟨α,hcard,hα,hfac⟩:=actual_weighted_factorization hAd hA0 hfree
  have hMassReal:=diskBoundaryDensity_probability hcard hα hfac hp hr0 hr1 hA
  have hMass:(∫x:CirclePoint,(diskBoundaryDensity α p r I (circleCoord x):ℂ)∂circleProbability)=1:=by
    have H:=congrArg Complex.ofReal hMassReal
    rw[←integral_complex_ofReal,Complex.ofReal_one] at H
    exact H
  obtain ⟨R,hR,M,hM,hEq⟩:=actual_disk_extended_transform_wider hMass hα hr0 hr1
  have hM1:AnalyticOnNhd ℂ M (Metric.closedBall 0 1):=hM.mono (Metric.closedBall_subset_closedBall hR.le)
  have hEqW(w:ℂ)(hw:‖w‖<1):M w=weightedCauchy (fun x=>diskBoundaryDensity α p r I (circleCoord x)) w:=
    (hEq w hw).trans (diskCauchyTransform_eq_weightedCauchy hMass hα hr0 hr1 hw)
  have hOrderLower:=actual_disk_transform_order_lower hp hr0 hr1 hcard hα hfac hAd hA0 hmin hfree hI hMass hEq
  have hOrderUpper:=actual_disk_transform_real_zero_bound hp hI hα hr0 hr1 hMass hM1 hEq
  obtain ⟨z₀,hz₀,hnz⟩:=actual_disk_transform_not_zero hp hI hα hr0 hr1 hMass hM1 hEq
  have hNR:∃z∈Metric.closedBall (0:ℂ) R,M z-1≠0:=⟨z₀,Metric.closedBall_subset_closedBall hR.le hz₀,hnz⟩
  let β:Multiset ℂ:=(0:ℂ)::ₘα
  have hβ(t:ℂ)(ht:t∈β):‖t‖<1:=by
    rcases Multiset.mem_cons.mp ht with h|h
    · simp[h]
    · exact hα t h
  have hUpper:({z:ℂ|‖z‖=1∧(M z-1).re=0}:Set ℂ).encard≤((2*β.card:ℕ):ℕ∞):=by
    simpa[β] using hOrderUpper
  have hOrd:∀z:ℂ,‖z‖≤1→analyticOrderAt (fun z=>M z-1) z=(β.count z:ℕ∞):=actual_disk_order_saturates hR (fun z hz=>(hM z hz).sub analyticAt_const) hNR β hβ hOrderLower hUpper
  have hMt(t:ℂ)(ht:t∈α):M t=1:=by
    have htB:t∈β:=Multiset.mem_cons_of_mem ht
    have H:0<β.count t:=Multiset.count_pos.mpr htB
    have hZ:t∈Metric.closedBall (0:ℂ) 1:=by rw[Metric.mem_closedBall,dist_zero_right];exact (hα t ht).le
    have hNZ:analyticOrderAt (fun z=>M z-1) t≠0:=by
      rw[hOrd t (hα t ht).le]
      exact_mod_cast H.ne'
    exact sub_eq_zero.mp (((hM1 t hZ).sub analyticAt_const).analyticOrderAt_ne_zero.mp hNZ)
  have hM0: M 0=1:=(actual_disk_extended_transform_boundary hMass hα hr0 hr1 hM1 hEq).1
  have hMB:∀z:ℂ,‖z‖=1→2*(M z).re=1+diskBoundaryDensity α p r I z:=
    (actual_disk_extended_transform_boundary hMass hα hr0 hr1 hM1 hEq).2
  obtain ⟨_,hDen,hΘ⟩:=diskThetaExtended_nonzero_den hI hα hr0 hr1 hMass hM1 hEq
  obtain ⟨J,hJ,hJn,hJW,hJNorm⟩:=actual_disk_J_exists hR hM hNR hα hDen hΘ hOrd
  let E:=diskAuxiliaryE α p r I M
  have hE:AnalyticOnNhd ℂ E (Metric.closedBall 0 1):=diskAuxiliaryE_analytic (p:=p) hI hα hr0 hr1 hM1 hDen
  have hEn:∀z:ℂ,‖z‖≤1→E z≠0:=fun z hz=>diskAuxiliaryE_ne_zero (p:=p) hI hDen hz
  have hE0:E 0=(1/Real.sqrt I:ℝ):=diskAuxiliaryE_zero hM0
  have hJE:=diskAuxiliaryE_boundary_norm hI hDen hMB hJNorm
  let δ:ℝ:=(M (r:ℂ)-1).re
  have hδ:M (r:ℂ)-1=(δ:ℂ):=by
    apply Complex.ext
    · rfl
    · exact actual_disk_delta_real hp hI hα hr0 hr1 hMass hEqW hMt
  have hRM:=actual_disk_RM_boundary hI hα hr0 hr1 hMass hM1 hEqW hMt hδ
  have hDN:=actual_disk_DN_equation hI hα hr0 hr1 hM1 hJ hDen hJn hJW hJNorm hRM
  let U(z:ℂ):ℝ:=(z*deriv J z/J z).re
  let V(z:ℂ):ℝ:=2*(z*deriv E z/E z).re
  have hU(z:ℂ)(hz:‖z‖=1):HasDerivAt (diskRadialU J z) (U z) 1:=
    diskRadialU_hasDerivAt (hJ z (Metric.mem_closedBall.mpr (by rw[dist_zero_right,hz]))) (hJn z hz.le)
  have hV(z:ℂ)(hz:‖z‖=1):HasDerivAt (diskRadialV E z) (V z) 1:=
    (diskRadialU_hasDerivAt (hE z (Metric.mem_closedBall.mpr (by rw[dist_zero_right,hz]))) (hEn z hz.le)).const_mul 2
  have hr:‖(r:ℂ)‖<1:=by simpa[Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0] using hr1
  have hαne:α≠0:=fun h=>by
    rw[h,Multiset.card_zero] at hcard
    omega
  have hB:0<1+(α.card:ℝ)*p/2:=by positivity
  have hIne:=actual_disk_DN_mean_any_delta hJ hE hJn hEn hJE hI hE0 U V
      (poissonKernel 0 (r:ℂ)) (diskPoissonSum α) hB
      (fun z hz=>diskPoisson_positive hr hz) (fun z hz=>diskPoissonSum_positive hα hαne hz) hU hV hDN
  exact ⟨δ,actual_weightedObjective_derivative_delta hp hr0 hr1 hI hcard hα hfac hMass hEqW hδ,
    fun h=>hIne.1 (by linarith),fun h=>hIne.2 (by linarith)⟩
end R552
