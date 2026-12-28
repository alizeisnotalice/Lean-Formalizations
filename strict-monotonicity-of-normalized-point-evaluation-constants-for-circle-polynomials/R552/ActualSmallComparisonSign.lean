module
public import R552.ActualSmallComparisonSupport
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem smallComparisonRight_midline {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ}
    (hr : z.re=Real.pi) : z∈smallComparisonRight n p := by
  have hu : z∈actualComparisonFullStrip := by unfold actualComparisonFullStrip; simp [hr,Real.pi_pos]
  have hoff := smallComparison_offset_half_lt (n:=n) p
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · exact (smallComparisonRight_upper p hy).mpr ⟨hu,by rw [smallComparison_actual_midline p hy hr]; exact hoff,
      by rw [smallComparison_actual_midline p hy hr]; linarith⟩
  · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using hy)
    rw [←he]
    exact smallComparisonRight_real p hu
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    have H : (conj z).re=Real.pi := by simpa [Complex.conj_re] using hr
    apply (smallComparisonRight_conj p).mp
    refine (smallComparisonRight_upper p hc).mpr ⟨by simpa [actualComparisonFullStrip,Complex.conj_re] using hu,?_,?_⟩
    · rw [smallComparison_actual_midline p hc H]; exact hoff
    · rw [smallComparison_actual_midline p hc H]; linarith

theorem smallComparisonFullL_midline {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hr : z.re=Real.pi) : (actualComparisonFullL n p z).re=(n+1:ℝ)/2 := by
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · rw [actualComparisonReflectedL_upper_eq p hy]
    exact smallComparison_L_midline hn p hp hy hr
  · let u (i : ℕ) := z+(((1:ℝ)/(i+1):ℝ):ℂ)*Complex.I
    have hu (i : ℕ) : u i∈upperHalfPlane := by
      change 0<(u i).im
      simp only [u,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_one,add_zero,←hy,zero_add]
      positivity
    have hN : Tendsto (fun i : ℕ=>(1:ℝ)/(i+1)) atTop (𝓝 0) := by
      have H := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H
    have hU : Tendsto u atTop (𝓝 z) := by
      have H := Complex.continuous_ofReal.tendsto 0 |>.comp hN
      simpa [u] using (H.mul_const Complex.I).const_add z
    have H := Complex.continuous_re.continuousAt.tendsto.comp
      ((smallComparisonFullL_differentiable hn p hp (smallComparisonRight_midline hn p hr)).continuousAt.tendsto.comp hU)
    have Heq : ∀ i, (actualComparisonFullL n p (u i)).re=(n+1:ℝ)/2 := by
      intro i; rw [actualComparisonReflectedL_upper_eq p (hu i)]
      exact smallComparison_L_midline hn p hp (hu i) (by simp [u,Complex.add_re,Complex.mul_re,hr])
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun i=>(Heq i).symm))
  · rw [←smallComparisonFullL_conj_re n p z]
    have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using hy
    rw [actualComparisonReflectedL_upper_eq p hc]
    exact smallComparison_L_midline hn p hp hc (by simpa [Complex.conj_re] using hr)

theorem smallComparisonPotential_right_boundary {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hr : z.re=Real.pi) :
    Tendsto (smallComparisonPotential n p) (𝓝[comparisonHalfStrip] z) (𝓝 0) := by
  have hR := smallComparisonRight_midline hn p hr
  let F (w : ℂ) := uniformOffset (p:ℝ)+Real.pi*(p:ℝ)*(actualComparisonFullL n p w).re-toothSlope n p*w.re
  have hF : ContinuousAt F z := (continuousAt_const.add (continuousAt_const.mul
    (Complex.continuous_re.continuousAt.comp (smallComparisonFullL_differentiable hn p hp hR).continuousAt))).sub
      (continuousAt_const.mul Complex.continuous_re.continuousAt)
  have hFz : F z=0 := by
    unfold F
    rw [smallComparisonFullL_midline hn p hp hr,hr]
    unfold uniformOffset toothSlope
    ring
  have h := hF.tendsto.mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
  rw [hFz] at h
  apply h.congr'
  filter_upwards [(show ∀ᶠ w in 𝓝 z,w∈smallComparisonRight n p from (smallComparisonRight_open hn p).mem_nhds hR).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hs
  exact (smallComparisonPotential_right_eq p ((smallComparisonRight_half_equiv hn p hs).mp hw)).symm

theorem smallComparisonPotential_left_boundary {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hr : z.re=0) (hy : z∈upperHalfPlane) :
    Tendsto (smallComparisonPotential n p) (𝓝[comparisonHalfStrip] z) (𝓝 0) := by
  have hZ : z=(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hr,Complex.mul_re,Complex.mul_im]
  have hX : (actualToothMap n p z).re=0 := by
    rw [hZ]; exact actualToothMap_axis p hy
  have hOff : 0<uniformOffset (p:ℝ) := by
    unfold uniformOffset
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hp)]
  let F (w : ℂ) := (actualToothMap n p w).re-toothSlope n p*w.re
  have hW := Complex.continuous_re.continuousAt.comp (actualToothMap_derivative hn p hy).continuousAt
  have hFc : ContinuousAt F z := hW.sub (continuousAt_const.mul Complex.continuous_re.continuousAt)
  have hFz : F z=0 := by simp [F,hX,hr]
  have H := hFc.tendsto.mono_left (nhdsWithin_le_nhds (s:=comparisonHalfStrip))
  rw [hFz] at H
  apply H.congr'
  have hEv : ∀ᶠ w in 𝓝 z,(actualToothMap n p w).re<uniformOffset (p:ℝ) :=
    hW.tendsto.eventually (Iio_mem_nhds (by change (actualToothMap n p z).re<_; rw [hX]; exact hOff))
  filter_upwards [hEv.filter_mono nhdsWithin_le_nhds,(show ∀ᶠ w in 𝓝 z,w∈upperHalfPlane from actual_upperHalfPlane_open.mem_nhds hy).filter_mono nhdsWithin_le_nhds] with w hw hyw
  unfold smallComparisonPotential F
  rw [smallComparisonReflectX_upper p hyw,if_pos hw.le]

theorem smallComparisonPotential_boundary_liminf {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈closure comparisonHalfStrip) (hnot : z∉comparisonHalfStrip)
    (δ : ℝ) (hδ : 0<δ) : ∀ᶠ w in 𝓝[comparisonHalfStrip] z,-δ≤smallComparisonPotential n p w := by
  have hRe : z.re∈Icc 0 Real.pi := (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
    (show comparisonHalfStrip⊆Complex.re ⁻¹' Icc 0 Real.pi from fun w hw=>⟨hw.1.le,hw.2.le⟩) hz
  have hE : z.re=0 ∨ z.re=Real.pi := by
    by_contra! h
    exact hnot ⟨lt_of_le_of_ne hRe.1 h.1.symm,lt_of_le_of_ne hRe.2 h.2⟩
  rcases hE with hr|hr
  · have hS : ContinuousAt (fun w:ℂ=> -(toothSlope n p*w.re)) z :=
      (continuousAt_const.mul Complex.continuous_re.continuousAt).neg
    have h := hS.tendsto.eventually_const_lt (show -δ < -(toothSlope n p*z.re) by rw [hr,mul_zero,neg_zero]; linarith)
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw hw'
    exact hw.le.trans (smallComparisonPotential_lower hn p hp.le hw')
  · exact ((smallComparisonPotential_right_boundary hn p hp.le hr).eventually_const_lt (neg_lt_zero.mpr hδ)).mono (fun _ hw=>hw.le)

theorem smallComparisonPotential_nonnegative {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈comparisonHalfStrip) : 0≤smallComparisonPotential n p z := by
  apply realSupport_strip_minimum (L:=toothSlope n p*Real.pi) ?_ ?_ ?_ ?_ hz
  · intro w hw; exact (smallComparisonPotential_local hn p hp.le hw).1.continuousWithinAt
  · intro w hw
    have h := smallComparisonPotential_lower hn p hp.le hw
    have H := mul_le_mul_of_nonneg_left hw.2.le (toothSlope_pos n p).le
    linarith
  · intro w hw; exact (smallComparisonPotential_local hn p hp.le hw).2
  · intro v hv hv' δ hδ; exact smallComparisonPotential_boundary_liminf hn p hp hv hv' δ hδ

end R552
