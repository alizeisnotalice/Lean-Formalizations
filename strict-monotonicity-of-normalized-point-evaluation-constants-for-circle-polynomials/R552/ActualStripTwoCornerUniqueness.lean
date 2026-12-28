module
public import R552.ActualStripMixtureBoundary
public import R552.ActualAnalyticStripMinimum
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def stripCornerBarrier (z : ℂ) : ℂ :=
    Complex.log (z+1)-Complex.log z+Complex.log ((Real.pi:ℂ)+1-z)-Complex.log ((Real.pi:ℂ)-z)

theorem stripCornerBarrier_analytic : AnalyticOnNhd ℂ stripCornerBarrier comparisonHalfStrip := by
  apply DifferentiableOn.analyticOnNhd _ comparisonHalfStrip_open
  intro z hz
  have h1 : z∈Complex.slitPlane := Or.inl hz.1
  have h2 : z+1∈Complex.slitPlane := Or.inl (by simp [Complex.add_re]; linarith [hz.1])
  have h3 : (Real.pi:ℂ)-z∈Complex.slitPlane := Or.inl (by simp [Complex.sub_re]; linarith [hz.2])
  have h4 : (Real.pi:ℂ)+1-z∈Complex.slitPlane := Or.inl (by simp [Complex.sub_re,Complex.add_re]; linarith [hz.2])
  unfold stripCornerBarrier
  exact (((((Complex.hasDerivAt_log h2).differentiableAt.comp z (differentiableAt_id.add_const 1)).sub
    (Complex.hasDerivAt_log h1).differentiableAt).add ((Complex.hasDerivAt_log h4).differentiableAt.comp z
      (differentiableAt_id.const_sub ((Real.pi:ℂ)+1)))).sub ((Complex.hasDerivAt_log h3).differentiableAt.comp z
      (differentiableAt_id.const_sub (Real.pi:ℂ)))).differentiableWithinAt

theorem stripCornerBarrier_nonnegative {z : ℂ} (hz : z∈comparisonHalfStrip) :
    0≤(stripCornerBarrier z).re := by
  have hn : ‖z‖>0 := norm_pos_iff.mpr (by intro H; rw [H] at hz; exact lt_irrefl _ hz.1)
  let w := (Real.pi:ℂ)-z
  have hw : 0<w.re := by unfold w; simp [Complex.sub_re]; exact hz.2
  have hm : ‖w‖>0 := norm_pos_iff.mpr (by intro H; rw [H,Complex.zero_re] at hw; linarith)
  have hnorm {u : ℂ} (hu : 0<u.re) : ‖u‖≤‖u+1‖ := by
    apply le_of_not_gt
    intro h
    have H := mul_self_lt_mul_self (norm_nonneg _) h
    repeat rw [←pow_two] at H
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply] at H
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero] at H
    nlinarith
  have hL := Real.log_le_log hn (hnorm hz.1)
  have hR := Real.log_le_log hm (hnorm hw)
  unfold stripCornerBarrier
  simp only [Complex.sub_re,Complex.add_re,Complex.log_re]
  rw [show (Real.pi:ℂ)+1-z=w+1 by unfold w; ring]
  change 0≤Real.log ‖z+1‖-Real.log ‖z‖+Real.log ‖w+1‖-Real.log ‖w‖
  linarith

theorem stripCornerBarrier_left_atTop :
    Tendsto (fun z=>(Complex.log (z+1)-Complex.log z).re) (𝓝[comparisonHalfStrip] (0:ℂ)) atTop := by
  have h₁ : Tendsto (fun z : ℂ=>Real.log ‖z+1‖) (𝓝[comparisonHalfStrip] 0) (𝓝 0) := by
    have hN : ContinuousAt (fun z : ℂ=>‖z+1‖) 0 := (continuous_id.add continuous_const).norm.continuousAt
    have hT : Tendsto (fun z : ℂ=>‖z+1‖) (𝓝[comparisonHalfStrip] 0) (𝓝 ‖(0:ℂ)+1‖) := hN.tendsto.mono_left nhdsWithin_le_nhds
    have H := (Real.continuousAt_log (by norm_num : ‖(0:ℂ)+1‖≠0)).tendsto.comp hT
    change Tendsto (fun z : ℂ=>Real.log ‖z+1‖) _ (𝓝 (Real.log ‖(0:ℂ)+1‖)) at H
    simpa using H
  have hn : Tendsto (fun z : ℂ=>‖z‖) (𝓝[comparisonHalfStrip] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have H := (continuous_norm.continuousAt (x:=(0:ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
      simpa only [norm_zero] using H
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact norm_pos_iff.mpr (by intro h; rw [h] at hz; exact lt_irrefl _ hz.1)
  have h₂ := Real.tendsto_log_nhdsGT_zero.comp hn
  apply tendsto_atTop.2
  intro B
  filter_upwards [h₁.eventually_const_lt (show (-1:ℝ)<0 by norm_num),h₂.eventually_le_atBot (-B-1)] with z hz hz'
  simp only [Complex.sub_re,Complex.log_re]
  change Real.log ‖z‖≤-B-1 at hz'
  linarith

theorem stripCornerBarrier_right_atTop :
    Tendsto (fun z=>(Complex.log ((Real.pi:ℂ)+1-z)-Complex.log ((Real.pi:ℂ)-z)).re)
      (𝓝[comparisonHalfStrip] (Real.pi:ℂ)) atTop := by
  have H : Tendsto (fun z : ℂ=>(Real.pi:ℂ)-z) (𝓝[comparisonHalfStrip] (Real.pi:ℂ)) (𝓝[comparisonHalfStrip] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ=>(Real.pi:ℂ)-z) := continuous_const.sub continuous_id
      have hh := hc.continuousAt (x:=(Real.pi:ℂ)) |>.continuousWithinAt (s:=comparisonHalfStrip)
      change Tendsto (fun z : ℂ=>(Real.pi:ℂ)-z) _ (𝓝 ((Real.pi:ℂ)-(Real.pi:ℂ))) at hh
      simpa only [sub_self] using hh
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change 0<((Real.pi:ℂ)-z).re ∧ ((Real.pi:ℂ)-z).re<Real.pi
      simp only [Complex.sub_re,Complex.ofReal_re]
      exact ⟨sub_pos.mpr hz.2,by linarith [hz.1]⟩
  apply (stripCornerBarrier_left_atTop.comp H).congr'
  filter_upwards with z
  change (Complex.log ((Real.pi:ℂ)-z+1)-Complex.log ((Real.pi:ℂ)-z)).re=_
  rw [show (Real.pi:ℂ)-z+1=(Real.pi:ℂ)+1-z by ring]

theorem stripTwoCorner_minimum {F : ℂ→ℂ} (hF : AnalyticOnNhd ℂ F comparisonHalfStrip)
    {C : ℝ} (hC : ∀ z∈comparisonHalfStrip, -C≤(F z).re)
    (hbd : ∀ z : ℂ,z.re∈({0,Real.pi}:Set ℝ) → z≠0 → z≠(Real.pi:ℂ) →
      ∀ ε>0,∀ᶠ w in 𝓝[comparisonHalfStrip] z,-ε≤(F w).re)
    {z : ℂ} (hz : z∈comparisonHalfStrip) : 0≤(F z).re := by
  by_contra! hneg
  let ε := -(F z).re/(2*(|(stripCornerBarrier z).re|+1))
  have hε : 0<ε := div_pos (neg_pos.mpr hneg) (by positivity)
  let G (w : ℂ) := F w+(ε:ℂ)*stripCornerBarrier w
  have hG : AnalyticOnNhd ℂ G comparisonHalfStrip := fun w hw=>(hF w hw).add (analyticAt_const.mul (stripCornerBarrier_analytic w hw))
  have hGL (w : ℂ) (hw : w∈comparisonHalfStrip) : -C≤(G w).re := by
    unfold G
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith [hC w hw,mul_nonneg hε.le (stripCornerBarrier_nonnegative hw)]
  have hGb : ∀ v∈closure comparisonHalfStrip,v∉comparisonHalfStrip → ∀ δ>0,∀ᶠ w in 𝓝[comparisonHalfStrip] v,-δ≤(G w).re := by
    intro v hv hvn δ hδ
    have hRe : v.re∈Icc 0 Real.pi := (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (show comparisonHalfStrip⊆Complex.re ⁻¹' Icc 0 Real.pi from fun z hz=>⟨hz.1.le,hz.2.le⟩) hv
    have hEdge : v.re∈({0,Real.pi}:Set ℝ) := by
      rw [mem_insert_iff,mem_singleton_iff]
      by_contra! H
      exact hvn ⟨lt_of_le_of_ne hRe.1 (Ne.symm H.1),lt_of_le_of_ne hRe.2 H.2⟩
    by_cases h0 : v=0
    · rw [h0]
      have h := stripCornerBarrier_left_atTop.eventually_ge_atTop (C/ε)
      filter_upwards [h,self_mem_nhdsWithin] with w hw hw'
      have hr : 0≤(Complex.log ((Real.pi:ℂ)+1-w)-Complex.log ((Real.pi:ℂ)-w)).re := by
        let u := (Real.pi:ℂ)-w
        have hu : 0<u.re := by unfold u; simp [Complex.sub_re]; exact hw'.2
        have hn : ‖u‖>0 := norm_pos_iff.mpr (by intro h; rw [h,Complex.zero_re] at hu; linarith)
        have hm : ‖u‖≤‖u+1‖ := by
          by_contra! h
          have H := mul_self_lt_mul_self (norm_nonneg _) h
          repeat rw [←pow_two] at H
          rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply] at H
          simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero] at H
          nlinarith
        have H := Real.log_le_log hn hm
        simp only [Complex.sub_re,Complex.log_re]
        rw [show (Real.pi:ℂ)+1-w=u+1 by unfold u; ring]
        change 0≤Real.log ‖u+1‖-Real.log ‖u‖
        linarith
      have H := (div_le_iff₀ hε).mp hw
      unfold G stripCornerBarrier
      simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H hr ⊢
      nlinarith [hC w hw',mul_nonneg hε.le hr]
    · by_cases hπ : v=(Real.pi:ℂ)
      · rw [hπ]
        have h := stripCornerBarrier_right_atTop.eventually_ge_atTop (C/ε)
        filter_upwards [h,self_mem_nhdsWithin] with w hw hw'
        have hn : ‖w‖>0 := norm_pos_iff.mpr (by intro h; rw [h] at hw'; exact lt_irrefl _ hw'.1)
        have hm : ‖w‖≤‖w+1‖ := by
          by_contra! h
          have H := mul_self_lt_mul_self (norm_nonneg _) h
          repeat rw [←pow_two] at H
          rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply] at H
          simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,add_zero] at H
          linarith [hw'.1]
        have hr := Real.log_le_log hn hm
        have H := (div_le_iff₀ hε).mp hw
        unfold G stripCornerBarrier
        simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re] at H ⊢
        nlinarith [hC w hw',mul_nonneg hε.le (sub_nonneg.mpr hr)]
      · filter_upwards [hbd v hEdge h0 hπ δ hδ,self_mem_nhdsWithin] with w hw hw'
        unfold G
        simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        linarith [mul_nonneg hε.le (stripCornerBarrier_nonnegative hw')]
  have H := real_analytic_strip_minimum_liminf Real.pi_pos comparisonHalfStrip_open (show comparisonHalfStrip⊆verticalStrip 0 Real.pi from Subset.rfl) hG hGL hGb hz
  unfold G at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hR : ε*(stripCornerBarrier z).re≤ -(F z).re/2 := by
    unfold ε
    have hp : 0 < |(stripCornerBarrier z).re| + 1 := by positivity
    field_simp [hp.ne']
    nlinarith [le_abs_self (stripCornerBarrier z).re]
  linarith

end R552
