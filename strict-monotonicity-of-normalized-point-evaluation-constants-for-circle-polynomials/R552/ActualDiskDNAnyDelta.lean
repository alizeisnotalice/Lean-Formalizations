module
public import R552.ActualDiskDNAlgebra
public import R552.ActualDiskDNMean
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_disk_E_mean_I_gt_one {J E:ℂ→ℂ}
    (hJ:AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE:AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn:∀z:ℂ,‖z‖≤1→J z≠0)(hEn:∀z:ℂ,‖z‖≤1→E z≠0)
    (hJE:∀z:ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    {I:ℝ}(hI:0<I)(hE0:E 0=(1/Real.sqrt I:ℝ)):1<I:=by
  let z(x:CirclePoint):ℂ:=AddCircle.toCircle x
  let f(x:CirclePoint):ℝ:=Real.log (‖E (z x)‖^2)
  have hz:Continuous z:=continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu(x:CirclePoint):‖z x‖=1:=Circle.norm_coe _
  have hEc:Continuous (fun x=>E (z x)):=hE.continuousOn.comp_continuous hz (fun t=>by simpa[Metric.mem_closedBall,dist_eq_norm,hu])
  have hf:Continuous f:=(hEc.norm.pow 2).log (fun t=>pow_ne_zero 2 (norm_ne_zero_iff.mpr (hEn _ (hu t).le)))
  have hInt:Integrable f circleProbability:=hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hneg(t:CirclePoint):f t<0:=by
    apply Real.log_neg (sq_pos_of_pos (norm_pos_iff.mpr (hEn _ (hu t).le)))
    rw[hJE _ (hu t)]
    linarith[sq_pos_of_pos (norm_pos_iff.mpr (hJn _ (hu t).le))]
  obtain ⟨x,_,hmax⟩:=isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ:Set CirclePoint).Nonempty) hf.continuousOn
  have h1:(∫t,f t∂circleProbability)≤f x:=by
    calc _≤∫t:CirclePoint,f x∂circleProbability:=integral_mono hInt (integrable_const _) (fun t=>hmax (mem_univ t))
      _=_:=by simp
  have H:=actual_disk_E_mean hI hE hEn hE0
  change (∫t,f t∂circleProbability)=Real.log I⁻¹ at H
  rw[H] at h1
  have hh:=Real.log_neg_iff (inv_pos.mpr hI) |>.mp (h1.trans_lt (hneg x))
  exact (inv_lt_one₀ hI).mp hh

/-- The mean-and-extremum proof closes even without a separate positivity
claim for δ. In the a<1 case the actual DN equation forces δ>0; in the a>1
case δ≤0 is already sufficient because I>1. -/
theorem actual_disk_DN_mean_any_delta {J E:ℂ→ℂ}
    (hJ:AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE:AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn:∀z:ℂ,‖z‖≤1→J z≠0)(hEn:∀z:ℂ,‖z‖≤1→E z≠0)
    (hJE:∀z:ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    {I:ℝ}(hI:0<I)(hE0:E 0=(1/Real.sqrt I:ℝ))
    (U V P S:ℂ→ℝ){a b δ:ℝ}(hb:0<b)
    (hP:∀z:ℂ,‖z‖=1→0<P z)(hS:∀z:ℂ,‖z‖=1→0<S z)
    (hU:∀z:ℂ,‖z‖=1→HasDerivAt (diskRadialU J z) (U z) 1)
    (hV:∀z:ℂ,‖z‖=1→HasDerivAt (diskRadialV E z) (V z) 1)
    (hDN:diskDNEquation J U V P S a b δ):
    (1<a→1+δ<I) ∧ (a<1→I<1+δ):=by
  by_cases hδ:0<δ
  · exact actual_disk_DN_mean_consequence hJ hE hJn hEn hJE hI hE0 U V P S hb hδ hP hS hU hV hDN
  have hδ':δ≤0:=le_of_not_gt hδ
  constructor
  · intro _
    have H:=actual_disk_E_mean_I_gt_one hJ hE hJn hEn hJE hI hE0
    linarith
  · intro ha
    let T:=Metric.sphere (0:ℂ) 1
    have hc:ContinuousOn (fun z=>‖J z‖) T:=hJ.continuousOn.norm.mono Metric.sphere_subset_closedBall
    obtain ⟨z,hz,hmax⟩:=(isCompact_sphere (0:ℂ) 1).exists_isMaxOn (show T.Nonempty from ⟨1,by simp[T]⟩) hc
    have hZ:‖z‖=1:=mem_sphere_zero_iff_norm.mp hz
    have hmax'(w:ℂ)(hw:‖w‖=1):‖J w‖≤‖J z‖:=hmax (mem_sphere_zero_iff_norm.mpr hw)
    have hsign:=actual_disk_DN_max_signs hJ hE hJn hEn hJE hZ hmax' (hU z hZ) (hV z hZ)
    have hUpos:0<‖J z‖^2:=sq_pos_of_pos (norm_pos_iff.mpr (hJn z hZ.le))
    have hu:‖J z‖^2<1:=by linarith[hJE z hZ,sq_pos_of_pos (norm_pos_iff.mpr (hEn z hZ.le))]
    have hInv:1<(‖J z‖^2)⁻¹:=(one_lt_inv₀ hUpos).mpr hu
    have hNeg:δ*((‖J z‖^2)⁻¹-1)≤0:=mul_nonpos_of_nonpos_of_nonneg hδ' (by linarith)
    have hNeg':δ*(‖J z‖^2)⁻¹-(1+δ)<0:=by nlinarith
    have hrhs:b*(δ*(‖J z‖^2)⁻¹-(1+δ))*P z+(a-1)*S z<0:=by
      have h1:=mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb hNeg') (hP z hZ)
      have h2:=mul_neg_of_neg_of_pos (show a-1<0 by linarith) (hS z hZ)
      linarith
    have hleft:0≤U z-(1+(‖J z‖^2)⁻¹)/2*V z:=sub_nonneg.mpr
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign.2).trans hsign.1)
    linarith[hDN z hZ]
end R552
