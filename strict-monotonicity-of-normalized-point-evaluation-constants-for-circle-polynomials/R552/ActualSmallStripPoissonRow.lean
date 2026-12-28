module
public import R552.ActualSmallStripPoissonKernel
public import R552.ActualStripWindowBoundary
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def smallStripPoissonPrimitive (z : ℂ) (t : ℝ) : ℝ :=
  -(periodicExp z-(Real.exp (-t):ℂ)).arg/Real.pi

theorem smallStripPoissonPrimitive_deriv {z : ℂ} (hz : z∈comparisonHalfStrip) (t : ℝ) :
    HasDerivAt (smallStripPoissonPrimitive z) (smallStripPoissonKernel t z).re t := by
  let q := periodicExp z
  let a := Real.exp (-t)
  have hS : q-(a:ℂ)∈Complex.slitPlane := Or.inr (by
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (periodicExp_im_pos hz).ne')
  have hR : HasDerivAt (fun s:ℝ=>Real.exp (-s)) (-a) t := by
    simpa [a,Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg' t)
  have hC := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hR).const_sub q
  have hL := ((Complex.hasDerivAt_log hS).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hC
  have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hL
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
    Complex.ofRealCLM_apply,Complex.imCLM_apply,Complex.ofReal_neg,neg_neg,←div_eq_mul_inv] at H
  have H' := H.neg.div_const Real.pi
  convert H' using 1
  · ext s; simp [smallStripPoissonPrimitive,Complex.log_im,Function.comp_def,q]
  · rw [smallStripPoisson_re t hz]
    simp only [Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,sub_zero,zero_mul,zero_sub,neg_neg]
    rw [smallStripPoisson_den_normSq t hz,periodicExp_im_formula]
    field_simp [Real.pi_ne_zero,Real.exp_ne_zero,(smallStripPoisson_den_pos t hz).ne']
    <;> ring

theorem smallStripPoissonPrimitive_bound {z : ℂ} (hz : z∈comparisonHalfStrip) (t : ℝ) :
    -1≤smallStripPoissonPrimitive z t ∧ smallStripPoissonPrimitive z t≤0 := by
  have h := Complex.arg_le_pi (periodicExp z-(Real.exp (-t):ℂ))
  have h0 := Complex.arg_nonneg_iff.mpr (show 0≤(periodicExp z-(Real.exp (-t):ℂ)).im by
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact (periodicExp_im_pos hz).le)
  unfold smallStripPoissonPrimitive
  exact ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith),div_nonpos_of_nonpos_of_nonneg (by linarith) Real.pi_pos.le⟩

theorem smallStripPoisson_re_continuous_param {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Continuous (fun t=>(smallStripPoissonKernel t z).re) := by
  have hEq : (fun t=>(smallStripPoissonKernel t z).re)=fun t=>Real.sin z.re/(2*Real.pi*(Real.cosh (z.im-t)-Real.cos z.re)) :=
    funext fun t=>smallStripPoisson_re t hz
  rw [hEq]
  apply continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp (continuous_const.sub continuous_id)).sub continuous_const))
  intro t
  exact (show 0<2*Real.pi*(Real.cosh (z.im-t)-Real.cos z.re) by positivity [smallStripPoisson_den_pos t hz]).ne'

theorem smallStripPoisson_interval {z : ℂ} (hz : z∈comparisonHalfStrip) (a b : ℝ) :
    ∫ t in a..b,(smallStripPoissonKernel t z).re=smallStripPoissonPrimitive z b-smallStripPoissonPrimitive z a := by
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>smallStripPoissonPrimitive_deriv hz t)
    ((smallStripPoisson_re_continuous_param hz).intervalIntegrable a b)

theorem smallStripPoisson_row {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Integrable (fun t=>(smallStripPoissonKernel t z).re) ∧ ∫ t,(smallStripPoissonKernel t z).re≤1 := by
  let f (t : ℝ) := (smallStripPoissonKernel t z).re
  have hI (t : ℝ) : ∫ u in -t..t,f u≤1 := by
    rw [smallStripPoisson_interval hz]
    linarith [(smallStripPoissonPrimitive_bound hz t).2,(smallStripPoissonPrimitive_bound hz (-t)).1]
  have hN : (fun t=>‖f t‖) = f := funext fun t=>Real.norm_of_nonneg (smallStripPoisson_re_nonneg t hz)
  have hi : Integrable f := by
    apply integrable_of_intervalIntegral_norm_bounded (l:=atTop) (a:=fun t:ℝ=>-t) (b:=id) 1
      (fun t => (smallStripPoisson_re_continuous_param hz).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id
    change ∀ᶠ t:ℝ in atTop,(∫ u in -t..t,‖f u‖)≤1
    rw [hN]
    exact Eventually.of_forall hI
  exact ⟨hi,le_of_tendsto (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id) (Eventually.of_forall hI)⟩

theorem smallStripPoisson_local_mass {y δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun z=>∫ t in Ioc (y-δ) (y+δ),(smallStripPoissonKernel t z).re)
      (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I)) (𝓝 1) := by
  have hE (t : ℝ) (ht : t≠y) : Tendsto (fun z=>smallStripPoissonPrimitive z t)
      (𝓝[comparisonHalfStrip] ((y:ℂ)*Complex.I))
      (𝓝 (if y<t then 0 else (-1:ℝ))) := by
    let z := (y:ℂ)*Complex.I
    have hI : (periodicExp z-(Real.exp (-t):ℂ)).im=0 := by unfold z; rw [periodicExp_imaginary]; simp only [Complex.sub_im,Complex.ofReal_im,sub_zero]
    have hR : (periodicExp z-(Real.exp (-t):ℂ)).re=Real.exp (-y)-Real.exp (-t) := by unfold z; rw [periodicExp_imaginary]; simp only [Complex.sub_re,Complex.ofReal_re]
    have hn : (periodicExp z-(Real.exp (-t):ℂ)).re≠0 := by rw [hR]; intro H; exact ht (by linarith [Real.exp_injective (sub_eq_zero.mp H)])
    have H := (actual_strip_arg_boundary hI hn).neg.div_const Real.pi
    have he : -(periodicExp z-(Real.exp (-t):ℂ)).arg/Real.pi=(if y<t then 0 else -1) := by
      rcases lt_or_gt_of_ne ht with h|h
      · rw [if_neg (by linarith : ¬y<t),Complex.arg_eq_pi_iff.mpr ⟨by rw [hR]; exact sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)),hI⟩]
        field_simp [Real.pi_ne_zero]
      · rw [if_pos h,Complex.arg_eq_zero_iff.mpr ⟨by rw [hR]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)),hI⟩]
        simp
    rw [he] at H
    exact H
  have H1 := hE (y-δ) (by linarith)
  have H2 := hE (y+δ) (by linarith)
  simp only [if_neg (by linarith : ¬y<y-δ),if_pos (by linarith : y<y+δ)] at H1 H2
  have H := H2.sub H1
  norm_num at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [←intervalIntegral.integral_of_le (by linarith : y-δ≤y+δ),smallStripPoisson_interval hz]

end R552
