module
public import R552.ActualToothHeightFactor
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothRootRatioLimit_ne_zero {n : ℕ} (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) : toothRootRatioLimit n p s≠0 := by
  have hu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hs0 : s≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  have hD : 0<toothBoundaryDerivative n p s := actual_tooth_root_radial_derivative_pos p hs
  unfold toothRootRatioLimit
  exact div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hD.ne')) hs0

theorem actual_toothHeightRatio_full_root_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (toothHeightRatio n p) (𝓝[Metric.ball 0 1] s) (𝓝 0) := by
  let M := circleMinimum n p
  let P := extremalPolynomial n p
  let H := diskToothHerglotz n p
  let R := toothRootRatio n p s
  let K := toothRootRatioLimit n p s
  have hM : 0<M := inv_pos.mpr (circleEvaluation_positive (by linarith [p.2]))
  have hK : 0<‖K‖ := norm_pos_iff.mpr (actual_toothRootRatioLimit_ne_zero p hs)
  have hR := (actual_toothRootRatio_full_limit hn p hs).norm
  have hD := (tendsto_const_nhds (x:=2*M)).mul hR
  have hD0 : 2*M*‖K‖≠0 := (mul_pos (mul_pos (by norm_num) hM) hK).ne'
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  have hHnorm (w : ℂ) (hw : w∈Metric.ball 0 1) : ‖H w‖=‖w-s‖*‖R w‖ := by
    have hws : w-s≠0 := sub_ne_zero.mpr (by intro h; rw [h] at hw; have H := mem_ball_zero_iff.mp hw; linarith)
    unfold R toothRootRatio
    rw [norm_div,show diskToothHerglotz n p w=H w from rfl]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hws)]
  by_cases h : s=1
  · have hN : Tendsto (fun w : ℂ => ‖w-s‖*‖P.eval w‖^(p:ℝ)) (𝓝[Metric.ball 0 1] s) (𝓝 0) := by
      have hC : Continuous (fun w : ℂ => ‖w-s‖*‖P.eval w‖^(p:ℝ)) :=
        (continuous_id.sub continuous_const).norm.mul (P.continuous.norm.rpow_const (fun _ => Or.inr (by linarith [p.2])))
      have H : Tendsto (fun w : ℂ => ‖w-s‖*‖P.eval w‖^(p:ℝ)) (𝓝[Metric.ball 0 1] s) (𝓝 (‖s-s‖*‖P.eval s‖^(p:ℝ))) := hC.continuousAt.continuousWithinAt
      simpa only [sub_self,norm_zero,zero_mul] using H
    have Hlim := hN.div hD hD0
    rw [zero_div] at Hlim
    apply Hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    change ‖w-s‖*‖P.eval w‖^(p:ℝ)/(2*M*‖R w‖)=toothHeightRatio n p w
    unfold toothHeightRatio
    change _=‖1-w‖^2*‖P.eval w‖^(p:ℝ)/(2*M*‖H w‖)
    rw [hHnorm w hw,norm_sub_rev (1:ℂ) w,←h]
    have hws : ‖w-s‖≠0 := by intro he; have he' := sub_eq_zero.mp (norm_eq_zero.mp he); rw [he'] at hw; have H := mem_ball_zero_iff.mp hw; linarith
    field_simp [hws]
  · have hsroot : s∈P.roots := hs.resolve_left h
    obtain ⟨Q,hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mp hsroot)
    let N (w : ℂ) := ‖1-w‖^2*‖w-s‖^((p:ℝ)-1)*‖Q.eval w‖^(p:ℝ)
    have hN : Tendsto N (𝓝[Metric.ball 0 1] s) (𝓝 0) := by
      have hC : Continuous N := ((continuous_const.sub continuous_id).norm.pow 2).mul
        ((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr (by linarith [p.2]))) |>.mul
        (Q.continuous.norm.rpow_const (fun _ => Or.inr (by linarith [p.2])))
      have hzero : N s=0 := by unfold N; rw [sub_self,norm_zero,Real.zero_rpow (show (p:ℝ)-1≠0 by linarith [p.2])]; ring
      rw [←hzero]
      exact hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have Hlim := hN.div hD hD0
    rw [zero_div] at Hlim
    apply Hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with w hw
    change N w/(2*M*‖R w‖)=toothHeightRatio n p w
    unfold N toothHeightRatio
    change _=‖1-w‖^2*‖P.eval w‖^(p:ℝ)/(2*M*‖H w‖)
    have hws : 0<‖w-s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by intro he; rw [he] at hw; have H := mem_ball_zero_iff.mp hw; linarith))
    rw [hHnorm w hw,show P=(X-C s)*Q from hQ,eval_mul,eval_sub,eval_X,eval_C,norm_mul,
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _),Real.rpow_sub_one hws.ne']
    field_simp [hws.ne']

theorem periodicExp_tendsto_disk {t : ℝ} :
    Tendsto periodicExp (𝓝[upperHalfPlane] (t:ℂ)) (𝓝[Metric.ball 0 1] (periodicExp t)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact (periodicExp_derivative t).continuousAt.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_ball_zero_iff.mpr (periodicExp_norm_lt hz)

theorem actualToothMap_endpoint_im_atBot {n : ℕ} (hn : 0<n) (p : StrictExponent) {t : ℝ}
    (hs : periodicExp t=1 ∨ periodicExp t∈(extremalPolynomial n p).roots) :
    Tendsto (fun z : ℂ => (actualToothMap n p z).im) (𝓝[upperHalfPlane] (t:ℂ)) atBot := by
  have h0 := (actual_toothHeightRatio_full_root_limit hn p hs).comp (periodicExp_tendsto_disk (t:=t))
  have hpos : Tendsto (fun z : ℂ => toothHeightRatio n p (periodicExp z)) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨h0,by filter_upwards [self_mem_nhdsWithin] with z hz; exact actual_toothHeightRatio_pos p (periodicExp_norm_lt hz)⟩
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hpos
  have hY : Tendsto (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 0) := by
    have H : Continuous (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) := continuous_const.mul Complex.continuous_im
    have HH : Tendsto (fun z : ℂ => (1+(n:ℝ)*p/2)*z.im) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 ((1+(n:ℝ)*p/2)*(t:ℂ).im)) := H.continuousAt.continuousWithinAt
    simpa using HH
  have h := hY.add_atBot hlog
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actualToothMap_im' p hz).symm

end R552
