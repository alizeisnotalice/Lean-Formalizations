module
public import R552.ActualStripWindowIntegrability
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actualStripMixture_integrable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    IntegrableOn (fun t=>((deriv (actualComparisonXi n p) t:ℝ):ℂ)*stripWindowPrimitive t z) (Ioi 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let g := deriv (actualComparisonXi n p)
  have hg : Integrable g μ := actualComparisonSeamMass_integrable hn p hp
  have hgC : Integrable (fun t=>(g t:ℂ)) μ := hg.ofReal
  obtain ⟨C,hC⟩ := stripWindowPrimitive_norm_bound hz
  apply (hg.norm.const_mul C).mono' (hgC.aestronglyMeasurable.mul (stripWindowPrimitive_continuous_param hz).aestronglyMeasurable)
  filter_upwards with t
  change ‖(g t:ℂ)*stripWindowPrimitive t z‖≤C*‖g t‖
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem actualStripMixture_re {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (actualStripMixture n p z).re=∫ t in Ioi (0:ℝ),deriv (actualComparisonXi n p) t*(stripWindowPrimitive t z).re := by
  unfold actualStripMixture
  change RCLike.re (∫ t in Ioi (0:ℝ),((deriv (actualComparisonXi n p) t:ℝ):ℂ)*stripWindowPrimitive t z)=_
  rw [←integral_re (actualStripMixture_integrable hn p hp hz)]
  apply integral_congr_ae
  filter_upwards with t
  change (((deriv (actualComparisonXi n p) t:ℝ):ℂ)*stripWindowPrimitive t z).re=_
  simp [Complex.mul_re]

theorem actualStripMixture_re_bounded {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    |(actualStripMixture n p z).re|≤actualComparisonC p := by
  rw [actualStripMixture_re hn p hp hz]
  let μ := volume.restrict (Ioi (0:ℝ))
  let g := deriv (actualComparisonXi n p)
  have hi : Integrable g μ := actualComparisonSeamMass_integrable hn p hp
  have hpos : 0≤ᵐ[μ] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (actualComparisonXi_derivative_pos hn p hp ht).le
  calc
    _≤∫ t,|g t*(stripWindowPrimitive t z).re| ∂μ := abs_integral_le_integral_abs
    _≤∫ t,g t ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun t=>abs_nonneg _) hi
      filter_upwards [hpos] with t ht
      rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left (stripWindowPrimitive_re_bounded t hz) ht).trans_eq (mul_one _)
    _=_ := actualComparisonSeamMass_total hn p hp

theorem actualStripMixture_re_right_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) (y : ℝ) :
    Tendsto (fun z=>(actualStripMixture n p z).re) (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let g := deriv (actualComparisonXi n p)
  have hi : Integrable g μ := actualComparisonSeamMass_integrable hn p hp
  have H : Tendsto (fun z=>∫ t,g t*(stripWindowPrimitive t z).re ∂μ)
      (𝓝[comparisonHalfStrip] ((Real.pi:ℂ)+(y:ℂ)*Complex.I)) (𝓝 (∫ t,(0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖g t‖)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hi.aestronglyMeasurable.mul (Complex.continuous_re.comp (stripWindowPrimitive_continuous_param hz)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Eventually.of_forall fun t=>by rw [norm_mul,Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (stripWindowPrimitive_re_bounded t hz) (abs_nonneg _)).trans_eq (mul_one _)
    · exact hi.norm
    · exact Eventually.of_forall fun t=>by simpa using (stripWindowPrimitive_right_limit t y).const_mul (g t)
  simp only [integral_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actualStripMixture_re hn p hp hz).symm

theorem actualStripMixture_re_left_limit {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ)) (y : ℝ) :
    Tendsto (fun z=>(actualStripMixture n p z).re) (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (actualSeamXi0 n p |y|-actualComparisonC p)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let g := deriv (actualComparisonXi n p)
  have hi : Integrable g μ := actualComparisonSeamMass_integrable hn p hp
  have H : Tendsto (fun z=>∫ t,g t*(stripWindowPrimitive t z).re ∂μ)
      (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I)) (𝓝 (∫ t,if |y|<t then -g t else 0 ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖g t‖)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hi.aestronglyMeasurable.mul (Complex.continuous_re.comp (stripWindowPrimitive_continuous_param hz)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact Eventually.of_forall fun t=>by rw [norm_mul,Real.norm_eq_abs]; exact (mul_le_mul_of_nonneg_left (stripWindowPrimitive_re_bounded t hz) (abs_nonneg _)).trans_eq (mul_one _)
    · exact hi.norm
    · have ha : ∀ᵐ t ∂μ,t≠|y| := by
        exact ae_restrict_of_ae (volume.ae_ne |y|)
      filter_upwards [ae_restrict_mem measurableSet_Ioi,ha] with t ht ht'
      have H := (stripWindowPrimitive_left_limit ht (Ne.symm ht')).const_mul (g t)
      by_cases h : |y|<t
      · simpa [h] using H
      · simpa [h] using H
  have he : (∫ t,if |y|<t then -g t else 0 ∂μ)=actualSeamXi0 n p |y|-actualComparisonC p := by
    have h : (fun t=>if |y|<t then -g t else 0)=(Ioi |y|).indicator (fun t=>-g t) := by
      funext t
      simp [Set.indicator,Ioi]
    rw [h,integral_indicator measurableSet_Ioi]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (abs_nonneg y)),integral_neg]
    change -(∫ t in Ioi |y|,deriv (actualComparisonXi n p) t)=_
    rw [actualComparisonSeamMass_tail hn p hp (abs_nonneg y)]
    ring
  rw [he] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (actualStripMixture_re hn p hp hz).symm

end R552
