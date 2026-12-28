module
public import R552.ActualSmallStripPoissonRow
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem smallStripPoisson_param_continuous {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Continuous (fun t=>smallStripPoissonKernel t z) := by
  unfold smallStripPoissonKernel
  exact continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).div
    (continuous_const.sub (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))) (fun t=>smallStripPoisson_den_ne t hz))

theorem smallStripPoisson_derivative_param_continuous {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Continuous (fun t=>smallStripPoissonDerivative t z) := by
  unfold smallStripPoissonDerivative
  exact (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).div
    (continuous_const.mul ((continuous_const.sub (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg))).pow 2))
    (fun t=>mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (pow_ne_zero _ (smallStripPoisson_den_ne t hz)))

theorem smallStripPoisson_norm_bound {z : ℂ} (hz : z∈comparisonHalfStrip) (t : ℝ) :
    ‖smallStripPoissonKernel t z‖≤(1/(2*Real.pi))*(3+2/Real.sin z.re) := by
  let q := periodicExp z
  let a : ℂ := Real.exp (-t)
  have hd : q-a≠0 := smallStripPoisson_den_ne t hz
  have hs := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hq : ‖q/(q-a)‖≤1/Real.sin z.re := by
    rw [norm_div,show ‖q‖=Real.exp (-z.im) from actual_periodicExp_norm z]
    have H := Complex.abs_im_le_norm (q-a)
    change |q.im-a.im|≤_ at H
    rw [show a.im=0 from Complex.ofReal_im _,sub_zero,show q.im=Real.exp (-z.im)*Real.sin z.re from periodicExp_im_formula z,
      abs_of_pos (mul_pos (Real.exp_pos _) hs)] at H
    exact (div_le_div_iff₀ (norm_pos_iff.mpr hd) hs).mpr (by simpa using H)
  have he : (q+a)/(q-a)=2*(q/(q-a))-1 := by field_simp [hd]; ring
  unfold smallStripPoissonKernel
  change ‖(Complex.I/(2*Real.pi:ℝ))*((q+a)/(q-a))‖≤_
  rw [he,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _≤‖2*(q/(q-a))‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _≤3+2/Real.sin z.re := by
      rw [norm_mul,norm_one,Complex.norm_ofNat] 
      rw [show 2/Real.sin z.re=2*(1/Real.sin z.re) by ring]
      linarith [hq]

def smallStripPoissonMixture (A : ℝ→ℝ) (z : ℂ) : ℂ := ∫ t,(A t:ℂ)*smallStripPoissonKernel t z
def smallStripPoissonMixtureD (A : ℝ→ℝ) (z : ℂ) : ℂ := ∫ t,(A t:ℂ)*smallStripPoissonDerivative t z

theorem smallStripPoissonMixture_integrable {A : ℝ→ℝ} (hA : Integrable A) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Integrable (fun t=>(A t:ℂ)*smallStripPoissonKernel t z) := by
  let C := (1/(2*Real.pi))*(3+2/Real.sin z.re)
  apply (hA.norm.const_mul C).mono'
    (hA.ofReal.aestronglyMeasurable.mul (smallStripPoisson_param_continuous hz).aestronglyMeasurable)
  filter_upwards with t
  change ‖(A t:ℂ)*smallStripPoissonKernel t z‖≤C*‖A t‖
  rw [norm_mul,Complex.norm_real]
  exact (mul_le_mul_of_nonneg_left (smallStripPoisson_norm_bound hz t) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem smallStripPoissonMixture_deriv {A : ℝ→ℝ} (hA : Integrable A) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    HasDerivAt (smallStripPoissonMixture A) (smallStripPoissonMixtureD A z) z := by
  let F (z : ℂ) (t : ℝ) := (A t:ℂ)*smallStripPoissonKernel t z
  let F' (z : ℂ) (t : ℝ) := (A t:ℂ)*smallStripPoissonDerivative t z
  have hcos : 0<1-Real.cos z.re := by
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hz.2.le hz.1
    exact sub_pos.mpr (by simpa using H)
  let S := comparisonHalfStrip∩{u : ℂ | (1-Real.cos z.re)/2<1-Real.cos u.re}
  have hS : S∈𝓝 z :=
    (comparisonHalfStrip_open.inter (isOpen_lt continuous_const (continuous_const.sub (Real.continuous_cos.comp Complex.continuous_re)))).mem_nhds
      ⟨hz,by change (1-Real.cos z.re)/2<1-Real.cos z.re; linarith⟩
  have hFmeas : ∀ᶠ u in 𝓝 z,AEStronglyMeasurable (F u) := by
    filter_upwards [comparisonHalfStrip_open.mem_nhds hz] with u hu
    exact hA.ofReal.aestronglyMeasurable.mul (smallStripPoisson_param_continuous hu).aestronglyMeasurable
  have hFi := smallStripPoissonMixture_integrable hA hz
  have hFm : AEStronglyMeasurable (F' z) := hA.ofReal.aestronglyMeasurable.mul (smallStripPoisson_derivative_param_continuous hz).aestronglyMeasurable
  let B := 1/(2*Real.pi*((1-Real.cos z.re)/2))
  have hBound : ∀ᵐ t ∂volume,∀ u∈S,‖F' u t‖≤B*‖A t‖ := by
    filter_upwards with t u hu
    unfold F'
    rw [norm_mul,Complex.norm_real,smallStripPoisson_derivative_norm t hu.1]
    apply (mul_le_mul_of_nonneg_left _ (norm_nonneg _)).trans_eq (mul_comm _ _)
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [show (1-Real.cos z.re)/2<1-Real.cos u.re from hu.2,Real.one_le_cosh (u.im-t)]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hFmeas hFi hFm hBound
    (hA.norm.const_mul B) (Eventually.of_forall fun t u hu=>(smallStripPoisson_derivative t hu.1).const_mul (A t:ℂ))).2

theorem smallStripPoissonMixture_analytic {A : ℝ→ℝ} (hA : Integrable A) :
    AnalyticOnNhd ℂ (smallStripPoissonMixture A) comparisonHalfStrip := by
  apply DifferentiableOn.analyticOnNhd _ comparisonHalfStrip_open
  intro z hz; exact (smallStripPoissonMixture_deriv hA hz).differentiableAt.differentiableWithinAt

theorem smallStripPoissonMixture_re {A : ℝ→ℝ} (hA : Integrable A) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (smallStripPoissonMixture A z).re=∫ t,A t*(smallStripPoissonKernel t z).re := by
  unfold smallStripPoissonMixture
  change RCLike.re (∫ t,(A t:ℂ)*smallStripPoissonKernel t z)=_
  rw [←integral_re (smallStripPoissonMixture_integrable hA hz)]
  congr 1
  funext t
  simp [Complex.mul_re]

theorem smallStripPoissonMixture_re_bound {A : ℝ→ℝ} (hA : Integrable A)
    {B : ℝ} (hB : 0≤B) (hn : ∀ t,0≤A t) (hAB : ∀ t,A t≤B)
    {z : ℂ} (hz : z∈comparisonHalfStrip) :
    0≤(smallStripPoissonMixture A z).re ∧ (smallStripPoissonMixture A z).re≤B := by
  rw [smallStripPoissonMixture_re hA hz]
  have hi := (smallStripPoissonMixture_integrable hA hz).re
  have hI : Integrable (fun t=>A t*(smallStripPoissonKernel t z).re) := by simpa [Complex.mul_re] using hi
  have hr := smallStripPoisson_row hz
  refine ⟨integral_nonneg fun t=>mul_nonneg (hn t) (smallStripPoisson_re_nonneg t hz),?_⟩
  calc
    _≤ ∫ t,B*(smallStripPoissonKernel t z).re :=
      integral_mono hI (hr.1.const_mul B) (fun t=>mul_le_mul_of_nonneg_right (hAB t) (smallStripPoisson_re_nonneg t hz))
    _≤ B := by rw [integral_const_mul]; nlinarith [mul_le_mul_of_nonneg_left hr.2 hB]

theorem smallStripPoissonMixtureD_bounds {A : ℝ→ℝ} (hA : Integrable A) (hn : ∀ t,0≤A t)
    {z : ℂ} (hz : z∈comparisonHalfStrip) (hx : Real.pi/2≤z.re) :
    (smallStripPoissonMixtureD A z).re≤0 ∧
      ‖smallStripPoissonMixtureD A z‖≤(∫ t,A t)/(2*Real.pi*(1-Real.cos z.re)) := by
  have hcos : 0<1-Real.cos z.re := by
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hz.2.le hz.1
    exact sub_pos.mpr (by simpa using H)
  let B := 1/(2*Real.pi*(1-Real.cos z.re))
  have hB (t : ℝ) : ‖smallStripPoissonDerivative t z‖≤B := by
    rw [smallStripPoisson_derivative_norm t hz]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Real.one_le_cosh (z.im-t)]
  have hI : Integrable (fun t=>(A t:ℂ)*smallStripPoissonDerivative t z) := by
    apply (hA.const_mul B).mono' (hA.ofReal.aestronglyMeasurable.mul (smallStripPoisson_derivative_param_continuous hz).aestronglyMeasurable)
    filter_upwards with t
    change ‖(A t:ℂ)*smallStripPoissonDerivative t z‖≤B*A t
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn t)]
    exact (mul_le_mul_of_nonneg_left (hB t) (hn t)).trans_eq (mul_comm _ _)
  constructor
  · unfold smallStripPoissonMixtureD
    change RCLike.re (∫ t,(A t:ℂ)*smallStripPoissonDerivative t z)≤0
    rw [←integral_re hI]
    exact integral_nonpos fun t=>by change ((A t:ℂ)*smallStripPoissonDerivative t z).re≤0; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hn t) (smallStripPoisson_derivative_re_nonpos t hz hx)
  · unfold smallStripPoissonMixtureD
    calc
      _≤∫ t,‖(A t:ℂ)*smallStripPoissonDerivative t z‖ := norm_integral_le_integral_norm _
      _≤∫ t,B*A t := integral_mono hI.norm (hA.const_mul B) (fun t=>by rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn t)]; exact (mul_le_mul_of_nonneg_left (hB t) (hn t)).trans_eq (mul_comm _ _))
      _=_ := by rw [integral_const_mul]; unfold B; ring

end R552
