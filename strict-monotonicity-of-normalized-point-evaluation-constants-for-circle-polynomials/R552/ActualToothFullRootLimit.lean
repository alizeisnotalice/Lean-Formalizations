module
public import R552.ActualRootArcControl
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

/-- Actual full interior approach to each root, including tangential sequences.
The radial quotient has already been identified by the true Herglotz integral;
a bounded length circular arc and Grönwall propagate that limit to all angles. -/
theorem actual_toothRootRatio_full_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) {s : ℂ}
    (hs : s=1 ∨ s∈(extremalPolynomial n p).roots) :
    Tendsto (toothRootRatio n p s) (𝓝[Metric.ball 0 1] s) (𝓝 (toothRootRatioLimit n p s)) := by
  let K := toothRootRatioLimit n p s
  let B (w : ℂ) := toothRegularCoeff n p s w-1
  let E := toothRootRatioForcing n p s
  let C := ‖B s‖+1
  let D := Real.exp (Real.pi*C)+Real.pi/(Real.pi*C)*(Real.exp (Real.pi*C)-1)
  have hC : 0<C := by positivity
  have hπC : 0<Real.pi*C := mul_pos Real.pi_pos hC
  have hD : 0<D := by
    have hp : 1≤Real.exp (Real.pi*C) := Real.one_le_exp hπC.le
    exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (div_nonneg Real.pi_pos.le hπC.le) (sub_nonneg.mpr hp))
  have hsu : ‖s‖=1 := hs.elim (fun h => by simp [h]) (fun h => (actual_extremal_root_property p h).1)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  let δ := η/(2*D)
  have hδ : 0<δ := by positivity
  have hB : ContinuousAt B s := (actual_toothRegularCoeff_continuousAt p hs).sub continuousAt_const
  obtain ⟨r₁,hr₁,h₁⟩ := Metric.continuousAt_iff.mp hB 1 zero_lt_one
  have hE : ContinuousAt E s := actual_toothRootRatioForcing_continuousAt p hs
  have hE0 : E s=0 := actual_toothRootRatioForcing_zero hn p hs
  obtain ⟨r₂,hr₂,h₂⟩ := Metric.continuousAt_iff.mp hE δ hδ
  obtain ⟨r₃,hr₃,h₃⟩ := Metric.tendsto_nhdsWithin_nhds.mp (actual_toothRootRatio_radial p hs) δ hδ
  refine ⟨min (1/2) (min r₁ (min r₂ r₃)),by positivity,?_⟩
  intro w hw hwnear
  have hw' : ‖w‖<1 := mem_ball_zero_iff.mp hw
  obtain ⟨ε,θ,hε,hεeq,hθ,h0,h1,hinside⟩ := actual_rootApproachArc_exists hsu hw'
  have hnear : ε<min (1/2) (min r₁ (min r₂ r₃)) := by simpa [dist_eq_norm,hεeq] using hwnear
  have hrs := lt_min_iff.mp hnear
  have hr₁' := (lt_min_iff.mp hrs.2).1
  have hr₂' := (lt_min_iff.mp (lt_min_iff.mp hrs.2).2).1
  have hr₃' := (lt_min_iff.mp (lt_min_iff.mp hrs.2).2).2
  have hcoeff (v : ℂ) (hv : ‖v-s‖=ε) : ‖B v‖≤C := by
    have h := h₁ (x:=v) (by rwa [dist_eq_norm,hv])
    rw [dist_eq_norm] at h
    calc ‖B v‖=‖(B v-B s)+B s‖ := by rw [sub_add_cancel]
      _≤‖B v-B s‖+‖B s‖ := norm_add_le _ _
      _≤C := by unfold C; linarith
  have hforcing (v : ℂ) (hv : ‖v-s‖=ε) : ‖E v‖≤δ := by
    have h := h₂ (x:=v) (by rwa [dist_eq_norm,hv])
    rw [dist_eq_norm,hE0,sub_zero] at h
    exact h.le
  have hstart : ‖toothRootRatio n p s (rootApproachArc s ε θ 0)-K‖≤δ := by
    rw [h0]
    have h := h₃ (x:=1-ε) (by simp; linarith) (by rw [Real.dist_eq,show 1-ε-1= -ε by ring,abs_neg,abs_of_pos hε]; exact hr₃')
    rw [dist_eq_norm] at h
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using h.le
  have H := actual_rootRatio_arc_control hn p hs hε hrs.1 (by linarith [Real.pi_pos] : |θ|≤Real.pi)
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
