module
public import R552.ActualStripWindowBoundary
public import R552.ActualComparisonSeamMass
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem stripWindowPrimitive_norm_bound {z : ℂ} (hz : z∈comparisonHalfStrip) :
    ∃ C : ℝ, ∀ t : ℝ, ‖stripWindowPrimitive t z‖≤C := by
  let S := segment ℝ ((Real.pi/2:ℝ):ℂ) z
  have hc0 : (((Real.pi/2:ℝ):ℂ))∈comparisonHalfStrip := by simp [comparisonHalfStrip,Real.pi_pos]
  have hS : S⊆comparisonHalfStrip := comparisonHalfStrip_convex.segment_subset hc0 hz
  have hcomp : IsCompact S := by
    unfold S
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous)
  obtain ⟨w,hw,hmin⟩ := hcomp.exists_isMinOn
    ⟨z,right_mem_segment _ _ _⟩ ((Real.continuous_sin.comp Complex.continuous_re).continuousOn)
  let δ := Real.sin w.re
  have hδ : 0<δ := Real.sin_pos_of_pos_of_lt_pi (hS hw).1 (hS hw).2
  refine ⟨2/(Real.pi*δ)*‖z-((Real.pi/2:ℝ):ℂ)‖+1,?_⟩
  intro t
  let F := stripWindowPrimitive t
  have hf (u : ℂ) (hu : u∈S) : HasFDerivWithinAt F (stripWindowKernel t u • (1:ℂ→L[ℝ]ℂ)) S u :=
    (stripWindowPrimitive_derivative t (hS hu)).complexToReal_fderiv.hasFDerivWithinAt
  have hB (u : ℂ) (hu : u∈S) : ‖stripWindowKernel t u • (1:ℂ→L[ℝ]ℂ)‖≤2/(Real.pi*δ) := by
    have H := stripWindowKernel_norm_bound t (hS hu)
    have hh : δ≤Real.sin u.re := hmin hu
    calc
      _≤‖stripWindowKernel t u‖*‖(1:ℂ→L[ℝ]ℂ)‖ := norm_smul_le _ _
      _=‖stripWindowKernel t u‖ := by simp
      _≤2/(Real.pi*Real.sin u.re) := H
      _≤_ := div_le_div_of_nonneg_left (by norm_num) (mul_pos Real.pi_pos hδ)
          (mul_le_mul_of_nonneg_left hh Real.pi_pos.le)
  have H := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hB (convex_segment (𝕜:=ℝ) ((Real.pi/2:ℝ):ℂ) z)
    (left_mem_segment ℝ ((Real.pi/2:ℝ):ℂ) z) (right_mem_segment ℝ ((Real.pi/2:ℝ):ℂ) z)
  have hI : (F ((Real.pi/2:ℝ):ℂ)).im=0 := by simp [F,stripWindowPrimitive,Complex.sub_im,Complex.mul_im]
  have hF0 : ‖F ((Real.pi/2:ℝ):ℂ)‖≤1 := by
    have he : F ((Real.pi/2:ℝ):ℂ)=((F ((Real.pi/2:ℝ):ℂ)).re:ℂ) := Complex.ext rfl (by simpa using hI)
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact stripWindowPrimitive_re_bounded t hc0
  calc ‖F z‖=‖(F z-F ((Real.pi/2:ℝ):ℂ))+F ((Real.pi/2:ℝ):ℂ)‖ := by rw [sub_add_cancel]
    _≤‖F z-F ((Real.pi/2:ℝ):ℂ)‖+‖F ((Real.pi/2:ℝ):ℂ)‖ := norm_add_le _ _
    _≤_ := add_le_add H hF0

theorem stripWindowPrimitive_continuous_param {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Continuous (fun t : ℝ=>stripWindowPrimitive t z) := by
  have hc (w : ℂ) (hw : w∈comparisonHalfStrip) : Continuous (fun t : ℝ=>stripWindowRaw t w) := by
    unfold stripWindowRaw
    apply continuous_const.mul
    apply Continuous.sub
    · apply continuous_iff_continuousAt.mpr
      intro t
      have h : periodicExp w-(Real.exp (-t):ℂ)∈Complex.slitPlane := Or.inr (by
        simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (periodicExp_im_pos hw).ne')
      exact (Complex.hasDerivAt_log h).continuousAt.comp (f:=fun s : ℝ=>periodicExp w-(Real.exp (-s):ℂ))
        (continuous_const.sub (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).continuousAt
    · apply continuous_iff_continuousAt.mpr
      intro t
      have h : periodicExp w-(Real.exp t:ℂ)∈Complex.slitPlane := Or.inr (by simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (periodicExp_im_pos hw).ne')
      exact (Complex.hasDerivAt_log h).continuousAt.comp (f:=fun s : ℝ=>periodicExp w-(Real.exp s:ℂ))
        (continuous_const.sub (Complex.continuous_ofReal.comp Real.continuous_exp)).continuousAt
  have h0 : ((Real.pi/2:ℝ):ℂ)∈comparisonHalfStrip := by simp [comparisonHalfStrip,Real.pi_pos]
  unfold stripWindowPrimitive
  exact (hc z hz).sub (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp (hc _ h0))))

theorem stripWindowKernel_continuous_param {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Continuous (fun t : ℝ=>stripWindowKernel t z) := by
  have hi := periodicExp_im_pos hz
  have hn (a : ℝ) : periodicExp z-(a:ℂ)≠0 := by
    intro h; have h' := congrArg Complex.im h; simp [Complex.sub_im] at h'; linarith
  unfold stripWindowKernel
  exact continuous_const.mul ((continuous_const.div (continuous_const.sub (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))) (fun t=>hn _)).sub
    (continuous_const.div (continuous_const.sub (Complex.continuous_ofReal.comp Real.continuous_exp)) (fun t=>hn _)))

def actualStripMixture (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    ∫ t in Ioi (0:ℝ),((deriv (actualComparisonXi n p) t:ℝ):ℂ)*stripWindowPrimitive t z

def actualStripMixtureDerivative (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    ∫ t in Ioi (0:ℝ),((deriv (actualComparisonXi n p) t:ℝ):ℂ)*stripWindowKernel t z

theorem actualStripMixture_hasDerivAt {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2<(p:ℝ))
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    HasDerivAt (actualStripMixture n p) (actualStripMixtureDerivative n p z) z := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let g := deriv (actualComparisonXi n p)
  let F (z : ℂ) (t : ℝ) := (g t:ℂ)*stripWindowPrimitive t z
  let F' (z : ℂ) (t : ℝ) := (g t:ℂ)*stripWindowKernel t z
  have hg : Integrable g μ := actualComparisonSeamMass_integrable hn p hp
  have hgC : Integrable (fun t=>(g t:ℂ)) μ := hg.ofReal
  have hsin : 0<Real.sin z.re := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  let S := comparisonHalfStrip∩{u : ℂ | Real.sin z.re/2<Real.sin u.re}
  have hS : S∈𝓝 z := (comparisonHalfStrip_open.inter (isOpen_lt continuous_const (Real.continuous_sin.comp Complex.continuous_re))).mem_nhds
    ⟨hz,by change Real.sin z.re/2<Real.sin z.re; linarith⟩
  have hFmeas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable (F u) μ := by
    filter_upwards [comparisonHalfStrip_open.mem_nhds hz] with u hu
    exact hgC.aestronglyMeasurable.mul (stripWindowPrimitive_continuous_param hu).aestronglyMeasurable
  obtain ⟨C,hC⟩ := stripWindowPrimitive_norm_bound hz
  have hFi : Integrable (F z) μ := by
    apply (hg.norm.const_mul C).mono' (hgC.aestronglyMeasurable.mul (stripWindowPrimitive_continuous_param hz).aestronglyMeasurable)
    filter_upwards with t
    change ‖(g t:ℂ)*stripWindowPrimitive t z‖≤C*‖g t‖
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hC t) (abs_nonneg (g t))
  have hFm : AEStronglyMeasurable (F' z) μ := hgC.aestronglyMeasurable.mul (stripWindowKernel_continuous_param hz).aestronglyMeasurable
  let B := 2/(Real.pi*(Real.sin z.re/2))
  have hBound : ∀ᵐ t ∂μ,∀ u∈S,‖F' u t‖≤B*‖g t‖ := by
    filter_upwards with t u hu
    have H := stripWindowKernel_norm_bound t hu.1
    have H' : ‖stripWindowKernel t u‖≤B := H.trans (div_le_div_of_nonneg_left (by norm_num)
      (mul_pos Real.pi_pos (half_pos hsin)) (mul_le_mul_of_nonneg_left hu.2.le Real.pi_pos.le))
    unfold F'
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left H' (norm_nonneg _)).trans_eq (mul_comm _ _)
  unfold actualStripMixture actualStripMixtureDerivative
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hFmeas hFi hFm hBound
    (hg.norm.const_mul B) (Eventually.of_forall fun t u hu=>(stripWindowPrimitive_derivative t hu.1).const_mul (g t:ℂ))).2

end R552
