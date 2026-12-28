module
public import R552.ActualUniformRatioODE
public import R552.ActualToothFullRootLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformRootRatioForcing (p : ℝ) (w : ℂ) : ℂ :=
    (uniformRegularCoeff p w-1)*uniformRootRatioLimit p+uniformForcing p/w

theorem actual_uniformRootRatioForcing_continuousAt (p : ℝ) : ContinuousAt (uniformRootRatioForcing p) 1 := by
  unfold uniformRootRatioForcing
  exact (((uniformRegularCoeff_continuousAt p).sub continuousAt_const).mul continuousAt_const).add
    (continuousAt_const.div continuousAt_id one_ne_zero)

theorem actual_uniformRootRatioForcing_zero {p : ℝ} (hp : 1<p) : uniformRootRatioForcing p 1=0 := by
  unfold uniformRootRatioForcing
  rw [uniformRegularCoeff_one,div_one]
  exact actual_uniformRootRatioLimit_equation hp

theorem actual_uniformRootRatio_arc_control {p : ℝ} (hp : 1<p) {ε θ C δ : ℝ}
    (hε : 0<ε) (hε' : ε<1/2) (hθ : |θ|≤Real.pi)
    (hC : 0≤C) (hδ : 0≤δ)
    (hinside : ∀ t∈Icc (0:ℝ) 1,‖rootApproachArc 1 ε θ t‖<1)
    (hcoeff : ∀ w : ℂ,‖w-1‖=ε→‖uniformRegularCoeff p w-1‖≤C)
    (hforcing : ∀ w : ℂ,‖w-1‖=ε→‖uniformRootRatioForcing p w‖≤δ)
    (hstart : ‖uniformRootRatio p (rootApproachArc 1 ε θ 0)-uniformRootRatioLimit p‖≤δ) :
    ‖uniformRootRatio p (rootApproachArc 1 ε θ 1)-uniformRootRatioLimit p‖
      ≤gronwallBound δ (Real.pi*C) (Real.pi*δ) 1 := by
  let A := rootApproachArc 1 ε θ
  let R := uniformRootRatio p
  let K := uniformRootRatioLimit p
  let F (t : ℝ) := R (A t)-K
  let B (t : ℝ) := uniformRegularCoeff p (A t)-1
  let E (t : ℝ) := uniformRootRatioForcing p (A t)
  let D (t : ℝ) := Complex.I*(θ:ℂ)*(B t*F t+E t)
  have hsu : ‖(1:ℂ)‖=1 := norm_one
  have hdist (t : ℝ) : ‖A t-1‖=ε := actual_rootApproachArc_dist hsu hε θ t
  have hnz (t : ℝ) : A t≠0 := by
    intro h
    have H := hdist t
    rw [h,zero_sub,norm_neg,hsu] at H
    linarith
  have hns (t : ℝ) : A t-1≠0 := by
    intro h; have H := hdist t; rw [h,norm_zero] at H; linarith
  have hd (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt F (D t) t := by
    have hR := actual_uniformRootRatio_ode hp (hinside t ht) (hnz t)
    have hA := actual_rootApproachArc_derivative 1 ε θ t
    have H := ((hR.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hA).sub_const K
    simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at H
    convert H using 1
    · rfl
    · change Complex.I*(θ:ℂ)*(B t*F t+E t)=Complex.I*(θ:ℂ)*(A t-1)*
        (((uniformRegularCoeff p (A t)-1)*R (A t)+uniformForcing p/A t)/(A t-1))
      unfold B F E uniformRootRatioForcing
      field_simp [hns t,hnz t]
      ring
  have hbound (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤(Real.pi*C)*‖F t‖+Real.pi*δ := by
    have hB : ‖B t‖≤C := hcoeff (A t) (hdist t)
    have hE : ‖E t‖≤δ := hforcing (A t) (hdist t)
    unfold D
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    calc _≤|θ| * (‖B t*F t‖+‖E t‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
      _≤|θ| * (C*‖F t‖+δ) := by rw [norm_mul]; gcongr
      _≤Real.pi*(C*‖F t‖+δ) := mul_le_mul_of_nonneg_right hθ (by positivity)
      _=_ := by ring
  have H := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hstart hbound
    1 (by simp : (1:ℝ)∈Icc 0 1)
  simpa only [sub_zero] using H

theorem actual_uniformRootRatio_full_limit {p : ℝ} (hp : 1<p) :
    Tendsto (uniformRootRatio p) (𝓝[Metric.ball 0 1] 1) (𝓝 (uniformRootRatioLimit p)) := by
  let K := uniformRootRatioLimit p
  let B (w : ℂ) := uniformRegularCoeff p w-1
  let E := uniformRootRatioForcing p
  let C := ‖B 1‖+1
  let D := Real.exp (Real.pi*C)+Real.pi/(Real.pi*C)*(Real.exp (Real.pi*C)-1)
  have hC : 0<C := by positivity
  have hπC : 0<Real.pi*C := mul_pos Real.pi_pos hC
  have hD : 0<D := by
    have hp : 1≤Real.exp (Real.pi*C) := Real.one_le_exp hπC.le
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (div_nonneg Real.pi_pos.le hπC.le) (sub_nonneg.mpr hp))
  have hsu : ‖(1:ℂ)‖=1 := norm_one
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let δ := η/(2*D)
  have hδ : 0<δ := by positivity
  have hB : ContinuousAt B 1 := (uniformRegularCoeff_continuousAt p).sub continuousAt_const
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.continuousAt_iff.mp hB 1 zero_lt_one
  have hE : ContinuousAt E 1 := actual_uniformRootRatioForcing_continuousAt p
  have hE0 : E 1=0 := actual_uniformRootRatioForcing_zero hp
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.continuousAt_iff.mp hE δ hδ
  obtain ⟨r₃,hr₃,h₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp (actual_uniformRootRatio_radial hp) δ hδ
  refine ⟨min (1/2) (min r₁ (min r₂ r₃)),by positivity,?_⟩
  intro w hw hwnear
  have hw' : ‖w‖<1 := mem_ball_zero_iff.mp hw
  obtain ⟨ε,θ,hε,hεeq,hθ,h0,h1,hinside⟩ := actual_rootApproachArc_exists hsu hw'
  have hnear : ε<min (1/2) (min r₁ (min r₂ r₃)) := by simpa [dist_eq_norm,hεeq] using hwnear
  have hrs := lt_min_iff.mp hnear
  have hr₁' := (lt_min_iff.mp hrs.2).1
  have hr₂' := (lt_min_iff.mp (lt_min_iff.mp hrs.2).2).1
  have hr₃' := (lt_min_iff.mp (lt_min_iff.mp hrs.2).2).2
  have hcoeff (v : ℂ) (hv : ‖v-1‖=ε) : ‖B v‖≤C := by
    have h := h₁ (x:=v) (by rwa [dist_eq_norm,hv])
    rw [dist_eq_norm] at h
    calc ‖B v‖=‖(B v-B 1)+B 1‖ := by rw [sub_add_cancel]
      _≤‖B v-B 1‖+‖B 1‖ := norm_add_le _ _
      _≤C := by unfold C; linarith
  have hforcing (v : ℂ) (hv : ‖v-1‖=ε) : ‖E v‖≤δ := by
    have h := h₂ (x:=v) (by rwa [dist_eq_norm,hv])
    rw [dist_eq_norm,hE0,sub_zero] at h
    exact h.le
  have hstart : ‖uniformRootRatio p (rootApproachArc 1 ε θ 0)-K‖≤δ := by
    rw [h0,mul_one]
    have h := h₃ (x:=1-ε) (by simp; linarith) (by rw [Real.dist_eq,show 1-ε-1= -ε by ring,abs_neg,abs_of_pos hε]; exact hr₃')
    rw [dist_eq_norm] at h
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h.le
  have H := actual_uniformRootRatio_arc_control hp hε hrs.1 (by linarith [Real.pi_pos] : |θ|≤Real.pi)
    hC.le hδ.le hinside hcoeff hforcing hstart
  rw [h1,gronwallBound_of_K_ne_0 hπC.ne'] at H
  simp only [mul_one] at H
  have he : δ*Real.exp (Real.pi*C)+(Real.pi*δ)/(Real.pi*C)*(Real.exp (Real.pi*C)-1)=η/2 := by
    calc _=δ*D := by unfold D; ring
      _=η/2 := by unfold δ; field_simp [hD.ne']
  rw [he] at H
  rw [dist_eq_norm]
  exact lt_of_le_of_lt H (by linarith)


end R552
