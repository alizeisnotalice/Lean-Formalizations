module
public import R552.ActualStripWindowKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def smallStripPoissonKernel (t : ℝ) (z : ℂ) : ℂ :=
  let q := periodicExp z
  let a : ℂ := Real.exp (-t)
  (Complex.I/(2*Real.pi:ℝ))*((q+a)/(q-a))

def smallStripPoissonDerivative (t : ℝ) (z : ℂ) : ℂ :=
  (periodicExp z*(Real.exp (-t):ℂ))/((Real.pi:ℝ)*(periodicExp z-(Real.exp (-t):ℂ))^2)

theorem smallStripPoisson_den_ne (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    periodicExp z-(Real.exp (-t):ℂ)≠0 := by
  intro H
  have h := congrArg Complex.im H
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero,Complex.zero_im] at h
  linarith [periodicExp_im_pos hz]

theorem smallStripPoisson_derivative (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    HasDerivAt (smallStripPoissonKernel t) (smallStripPoissonDerivative t z) z := by
  let a : ℂ := Real.exp (-t)
  have ha := smallStripPoisson_den_ne t hz
  have H := (((periodicExp_derivative z).add_const a).div ((periodicExp_derivative z).sub_const a) ha).const_mul
    (Complex.I/(2*Real.pi:ℝ))
  convert H using 1
  · rfl
  · unfold smallStripPoissonDerivative
    dsimp [a]
    field_simp [ha,show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]
    ring_nf
    simp [Complex.I_sq] <;> ring

theorem smallStripPoisson_real_exp (z : ℂ) : (periodicExp z).re=Real.exp (-z.im)*Real.cos z.re := by
  have h : z=(z.im:ℂ)*Complex.I+(z.re:ℂ) := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  conv_lhs => rw [h]
  unfold periodicExp
  rw [add_mul,Complex.exp_add]
  have he := periodicExp_imaginary z.im
  unfold periodicExp at he
  rw [he,Complex.exp_mul_I]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_re,Complex.cos_ofReal_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul,sub_zero]

theorem smallStripPoisson_den_normSq (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    Complex.normSq (periodicExp z-(Real.exp (-t):ℂ))=
      2*Real.exp (-z.im)*Real.exp (-t)*(Real.cosh (z.im-t)-Real.cos z.re) := by
  rw [Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,
    periodicExp_im_formula,smallStripPoisson_real_exp,Real.cosh_eq]
  have h1 : Real.exp (-z.im)*Real.exp (-t)*Real.exp (z.im-t)=Real.exp (-t)^2 := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_nat_mul]
    congr 1; push_cast; ring
  have h2 : Real.exp (-z.im)*Real.exp (-t)*Real.exp (-(z.im-t))=Real.exp (-z.im)^2 := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_nat_mul]
    congr 1; push_cast; ring
  nlinarith [Real.sin_sq_add_cos_sq z.re,
    congrArg (fun s:ℝ=>Real.exp (-z.im)^2*s) (Real.sin_sq_add_cos_sq z.re)]

theorem smallStripPoisson_den_pos (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    0<Real.cosh (z.im-t)-Real.cos z.re := by
  have hC : Real.cos z.re<1 := by
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num) hz.2.le hz.1
    simpa using H
  linarith [Real.one_le_cosh (z.im-t)]

theorem smallStripPoisson_re (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    (smallStripPoissonKernel t z).re=Real.sin z.re/(2*Real.pi*(Real.cosh (z.im-t)-Real.cos z.re)) := by
  let q := periodicExp z
  let a : ℝ := Real.exp (-t)
  have hd := smallStripPoisson_den_pos t hz
  have hN := smallStripPoisson_den_normSq t hz
  have hQ := Complex.normSq_pos.mpr (smallStripPoisson_den_ne t hz)
  unfold smallStripPoissonKernel
  change ((Complex.I/(2*Real.pi:ℝ))*((q+(a:ℂ))/(q-(a:ℂ)))).re=_
  rw [Complex.mul_re,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.I_re,Complex.I_im,zero_div,zero_mul,zero_sub,Complex.div_im]
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,sub_zero]
  rw [←sub_div]
  change -(1/(2*Real.pi)*((q.im*(q.re-a)-(q.re+a)*q.im)/Complex.normSq (q-(a:ℂ))))=_
  change Complex.normSq (q-(a:ℂ))=2*Real.exp (-z.im)*a*(Real.cosh (z.im-t)-Real.cos z.re) at hN
  rw [hN,show q.im=Real.exp (-z.im)*Real.sin z.re from periodicExp_im_formula z]
  field_simp [Real.pi_ne_zero,hd.ne',Real.exp_ne_zero,show a≠0 from Real.exp_ne_zero _]
  <;> ring

theorem smallStripPoisson_re_nonneg (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    0≤(smallStripPoissonKernel t z).re := by
  rw [smallStripPoisson_re t hz]
  exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).le (by positivity [smallStripPoisson_den_pos t hz])

theorem smallStripPoisson_derivative_norm (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    ‖smallStripPoissonDerivative t z‖=1/(2*Real.pi*(Real.cosh (z.im-t)-Real.cos z.re)) := by
  have Hd := smallStripPoisson_den_normSq t hz
  unfold smallStripPoissonDerivative
  rw [norm_div,norm_mul,norm_mul,norm_pow,←Complex.normSq_eq_norm_sq,
    actual_periodicExp_norm,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),abs_of_pos Real.pi_pos,Hd]
  field_simp [Real.pi_ne_zero,Real.exp_ne_zero,(smallStripPoisson_den_pos t hz).ne']
  <;> ring

theorem smallStripPoisson_derivative_re_nonpos (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip)
    (hx : Real.pi/2≤z.re) : (smallStripPoissonDerivative t z).re≤0 := by
  let q := periodicExp z
  let a : ℝ := Real.exp (-t)
  have hd : q-(a:ℂ)≠0 := smallStripPoisson_den_ne t hz
  have hd' : 0<Complex.normSq (q-(a:ℂ)) := Complex.normSq_pos.mpr hd
  have hqr : q.re≤0 := by
    rw [show q.re=Real.exp (-z.im)*Real.cos z.re from smallStripPoisson_real_exp z]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      have H := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤Real.pi/2 by positivity) hz.2.le hx
      rwa [Real.cos_pi_div_two] at H)
  have ha : 0<a := Real.exp_pos _
  -- exact real part after rationalization, using q*(conj(q-a))²
  have H : (smallStripPoissonDerivative t z).re=
      a*(q.re*(q.re^2+q.im^2+a^2)-2*a*(q.re^2+q.im^2))/(Real.pi*(Complex.normSq (q-(a:ℂ)))^2) := by
    unfold smallStripPoissonDerivative
    change ((q*(a:ℂ))/((Real.pi:ℝ)*(q-(a:ℂ))^2)).re=_
    rw [Complex.div_re,Complex.normSq_mul,pow_two,Complex.normSq_mul,Complex.normSq_ofReal]
    simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    field_simp [Real.pi_ne_zero,hd'.ne']
    ring
  rw [H]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos ha.le
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hqr (show 0≤q.re^2+q.im^2+a^2 by positivity),
    mul_nonneg ha.le (show 0≤q.re^2+q.im^2 by positivity)]

end R552
