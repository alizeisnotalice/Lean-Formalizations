module
public import R552.ActualComparisonFullStripData
public import R552.ActualLargeSectorKernels
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem comparisonHalfStrip_conj_mem {z : ℂ} (hz : z∈comparisonHalfStrip) :
    conj z∈comparisonHalfStrip := by simpa [comparisonHalfStrip,Complex.conj_re] using hz

theorem comparisonHalfStrip_conj_tendsto (z : ℂ) :
    Tendsto conj (𝓝[comparisonHalfStrip] z) (𝓝[comparisonHalfStrip] (conj z)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with w hw; exact comparisonHalfStrip_conj_mem hw⟩

theorem actualComparisonDisplacement_conj_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (actualComparisonDisplacement n p (conj z)).re=(actualComparisonDisplacement n p z).re := by
  have h : z∈actualComparisonFullStrip := ⟨hz.1,hz.2.trans (by linarith [Real.pi_pos])⟩
  unfold actualComparisonDisplacement
  rw [actualComparisonFullL_conj hn p hp h]
  simp [Complex.sub_re,Complex.mul_re]

theorem actualComparisonDisplacement_left_all {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    (y : ℝ) (hy : y≠0) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re)
      (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (actualSeamXi0 n p |y|-actualComparisonC p)) := by
  rcases lt_or_gt_of_ne hy with h|h
  · have H := actualComparisonDisplacement_left_boundary hn p hp (y := -y) (by linarith)
    have hc : conj ((y:ℂ)*Complex.I)=((-y:ℝ):ℂ)*Complex.I := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    have hT := comparisonHalfStrip_conj_tendsto ((y:ℂ)*Complex.I)
    rw [hc] at hT
    have HH := H.comp hT
    rw [abs_of_neg h]
    apply HH.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact actualComparisonDisplacement_conj_re hn p hp.le hz
  · rw [abs_of_pos h]
    exact actualComparisonDisplacement_left_boundary hn p hp h

theorem actualComparisonDisplacement_right_all {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    (y : ℝ) (hy : y≠0) :
    Tendsto (fun z=>(actualComparisonDisplacement n p z).re)
      (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  rcases lt_or_gt_of_ne hy with h|h
  · have H := actualComparisonDisplacement_right_boundary hn p hp (y := -y) (by linarith)
    have hc : conj ((Real.pi:ℂ)+(y:ℂ)*Complex.I)=(Real.pi:ℂ)+((-y:ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    have hT := comparisonHalfStrip_conj_tendsto ((Real.pi:ℂ)+(y:ℂ)*Complex.I)
    rw [hc] at hT
    apply (H.comp hT).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact actualComparisonDisplacement_conj_re hn p hp.le hz
  · exact actualComparisonDisplacement_right_boundary hn p hp h

theorem actualComparisonDisplacement_nonpos {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (actualComparisonDisplacement n p z).re≤0 := by
  have H := stripTwoCorner_minimum (F:= fun w=>-actualComparisonDisplacement n p w) (C:=(n+1:ℝ) + |actualComparisonLambda n p| * Real.pi + |actualComparisonC p|)
    (fun w hw=>(actualComparisonDisplacement_analytic hn p hp.le w hw).neg)
    (fun w hw=>by rw [Complex.neg_re]; linarith [(abs_le.mp (actualComparisonDisplacement_bounded hn p hp.le w hw)).2]) ?_ hz
  · rwa [Complex.neg_re,neg_nonneg] at H
  · intro v hv h0 hπ ε hε
    rcases hv with hv|hv
    · have hRe : v.re=0 := hv
      have he : v=(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hRe,Complex.mul_re,Complex.mul_im]
      have hi : v.im≠0 := by intro H; apply h0; rw [he,H]; simp
      have hl := actualComparisonDisplacement_left_all hn p hp v.im hi
      have hbound : actualSeamXi0 n p |v.im|-actualComparisonC p≤0 := by
        have ha : 0 < |v.im| := abs_pos.mpr hi
        have hR := actualComparisonXi_range hn p hp |v.im| ha
        unfold actualSeamXi0
        simp [ha, hR.2.le]
      rw [he]
      filter_upwards [hl.eventually_lt_const (show actualSeamXi0 n p |v.im|-actualComparisonC p<ε by linarith)] with w hw
      rw [Complex.neg_re]
      linarith
    · have hRe : v.re=Real.pi := hv
      have he : v=(Real.pi:ℂ)+(v.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hRe,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      have hi : v.im≠0 := by intro H; apply hπ; rw [he,H]; simp
      rw [he]
      filter_upwards [(actualComparisonDisplacement_right_all hn p hp v.im hi).eventually_lt_const hε] with w hw
      rw [Complex.neg_re]
      linarith

theorem actualComparisonDisplacement_re_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (actualComparisonDisplacement n p z).re=(actualStripMixture n p z).re :=
  actualStripMixture_re_eq hn p hp (actualComparisonDisplacement_analytic hn p hp.le)
    (actualComparisonDisplacement_bounded hn p hp.le)
    (actualComparisonDisplacement_left_all hn p hp)
    (actualComparisonDisplacement_right_all hn p hp) hz

theorem actualComparisonL_mixture_derivative {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) (hy : z∈upperHalfPlane) :
    HasDerivAt (actualComparisonL n p) ((actualComparisonLambda n p:ℝ)+actualStripMixtureDerivative n p z) z := by
  have hdom := actualComparisonL_domain hn p hp.le hy hz.1.le (hz.2.trans (by linarith [Real.pi_pos])).le
  have hL := actualComparisonL_derivative hn p hy hdom
  let l := uniformHerglotz (p:ℝ) (periodicExp (uniformToothInverse (p:ℝ) p.2 (actualToothMap n p z)))/
        uniformForcing (p:ℝ)*(diskToothHerglotz n p (periodicExp z))⁻¹/(2*Real.pi:ℝ)
  have hL' : HasDerivAt (actualComparisonL n p) l z := hL
  have hF' : HasDerivAt (actualComparisonFullL n p) l z := by
    apply hL'.congr_of_eventuallyEq
    filter_upwards [actual_upperHalfPlane_open.mem_nhds hy] with w hw
    exact actualComparisonReflectedL_upper_eq p hw
  have hd : HasDerivAt (actualComparisonDisplacement n p) (l-(actualComparisonLambda n p:ℝ)) z := by
    unfold actualComparisonDisplacement
    simpa using (hF'.sub ((hasDerivAt_id z).const_mul ((actualComparisonLambda n p:ℝ):ℂ))).sub_const ((actualComparisonC p:ℝ):ℂ)
  have he := actual_analytic_derivative_eq_of_re_eq comparisonHalfStrip_open hz hd
    (actualStripMixture_hasDerivAt hn p hp hz) (fun w hw=>actualComparisonDisplacement_re_eq hn p hp hw)
  have hh : l=(actualComparisonLambda n p:ℝ)+actualStripMixtureDerivative n p z := by rw [←he]; ring
  rwa [←hh]

theorem actualStripMixtureDerivative_fourthCone {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) (hx : 3*Real.pi/4<z.re) (hy : 0≤z.im) :
    FourthCone (actualStripMixtureDerivative n p z) := by
  unfold actualStripMixtureDerivative
  apply fourthCone_integral
  · let g := deriv (actualComparisonXi n p)
    let mu := volume.restrict (Ioi (0:ℝ))
    have hi : Integrable g mu := actualComparisonSeamMass_integrable hn p hp
    apply (hi.norm.const_mul (2/(Real.pi*Real.sin z.re))).mono'
      (hi.ofReal.aestronglyMeasurable.mul (stripWindowKernel_continuous_param hz).aestronglyMeasurable)
    filter_upwards with t
    change ‖(g t:ℂ)*stripWindowKernel t z‖≤2/(Real.pi*Real.sin z.re)*‖g t‖
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (stripWindowKernel_norm_bound t hz) (norm_nonneg _)).trans_eq (mul_comm _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hk := actual_largeSector_stripWindowKernel hz hx hy ht
    have hg := (actualComparisonXi_derivative_pos hn p hp ht).le
    unfold FourthCone
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
    exact ⟨mul_nonneg hg hk.1.le,mul_nonpos_of_nonneg_of_nonpos hg hk.2.1,
      by rw [←mul_neg]; exact mul_le_mul_of_nonneg_left hk.2.2.le hg⟩

end R552
