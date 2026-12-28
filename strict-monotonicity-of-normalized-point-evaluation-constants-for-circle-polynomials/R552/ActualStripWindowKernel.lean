module
public import R552.ActualComparisonReflectGap
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def comparisonHalfStrip : Set ℂ := {z | 0<z.re ∧ z.re<Real.pi}

def stripWindowRaw (t : ℝ) (z : ℂ) : ℂ :=
  -Complex.I/(Real.pi:ℝ)*(Complex.log (periodicExp z-(Real.exp (-t):ℂ))-
    Complex.log (periodicExp z-(Real.exp t:ℂ)))

def stripWindowKernel (t : ℝ) (z : ℂ) : ℂ :=
  (1/(Real.pi:ℝ))*(periodicExp z/(periodicExp z-(Real.exp (-t):ℂ))-
    periodicExp z/(periodicExp z-(Real.exp t:ℂ)))

def stripWindowPrimitive (t : ℝ) (z : ℂ) : ℂ :=
  stripWindowRaw t z-Complex.I*((stripWindowRaw t (Real.pi/2:ℝ)).im:ℝ)

theorem comparisonHalfStrip_open : IsOpen comparisonHalfStrip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)

theorem comparisonHalfStrip_convex : Convex ℝ comparisonHalfStrip := by
  intro x hx y hy a b ha hb hab
  change 0<(a • x+b • y).re ∧ (a • x+b • y).re<Real.pi
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hx' := hx.1; have hx'' := hx.2; have hy' := hy.1; have hy'' := hy.2
  rcases ha.eq_or_lt with he|he
  · rw [←he,zero_add] at hab
    rw [←he,hab]; simpa [comparisonHalfStrip] using hy
  · exact ⟨by nlinarith [mul_pos he hx',mul_nonneg hb hy'.le],
      by nlinarith [mul_pos he (sub_pos.mpr hx''),mul_nonneg hb (sub_nonneg.mpr hy''.le),congrArg (fun x : ℝ=>x*Real.pi) hab]⟩

theorem periodicExp_im_formula (z : ℂ) : (periodicExp z).im=Real.exp (-z.im)*Real.sin z.re := by
  have h : z=(z.im:ℂ)*Complex.I+(z.re:ℂ) := by apply Complex.ext <;> simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  conv_lhs => rw [h]
  unfold periodicExp
  rw [add_mul,Complex.exp_add]
  have he := periodicExp_imaginary z.im
  unfold periodicExp at he
  rw [he,Complex.exp_mul_I]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  simp [Complex.mul_im,Complex.mul_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,Complex.cos_ofReal_re,Complex.cos_ofReal_im]

theorem periodicExp_im_pos {z : ℂ} (hz : z∈comparisonHalfStrip) : 0<(periodicExp z).im := by
  rw [periodicExp_im_formula]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)

theorem stripWindowRaw_derivative (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    HasDerivAt (stripWindowRaw t) (stripWindowKernel t z) z := by
  have hi := periodicExp_im_pos hz
  have hslit (a : ℝ) : periodicExp z-(a:ℂ)∈Complex.slitPlane := Or.inr (by simp [Complex.sub_im,hi.ne'])
  have h1 := (Complex.hasDerivAt_log (hslit (Real.exp (-t)))).comp z ((periodicExp_derivative z).sub_const (Real.exp (-t):ℂ))
  have h2 := (Complex.hasDerivAt_log (hslit (Real.exp t))).comp z ((periodicExp_derivative z).sub_const (Real.exp t:ℂ))
  have h := (h1.sub h2).const_mul (-Complex.I/(Real.pi:ℝ))
  convert h using 1
  · rfl
  · unfold stripWindowKernel
    ring_nf
    simp [Complex.I_sq,sub_eq_add_neg]

theorem stripWindowPrimitive_derivative (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    HasDerivAt (stripWindowPrimitive t) (stripWindowKernel t z) z :=
  (stripWindowRaw_derivative t hz).sub_const _

theorem stripWindowKernel_norm_bound (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    ‖stripWindowKernel t z‖≤2/(Real.pi*Real.sin z.re) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  have hbound (a : ℝ) : ‖periodicExp z/(periodicExp z-(a:ℂ))‖≤1/Real.sin z.re := by
    rw [norm_div,actual_periodicExp_norm]
    have H := Complex.abs_im_le_norm (periodicExp z-(a:ℂ))
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,periodicExp_im_formula,abs_of_pos (mul_pos (Real.exp_pos _) hsin)] at H
    have hn : 0<‖periodicExp z-(a:ℂ)‖ := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hsin) H
    exact (div_le_div_iff₀ hn hsin).mpr (by simpa using H)
  unfold stripWindowKernel
  rw [norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc _≤(1/Real.pi)*(‖periodicExp z/(periodicExp z-(Real.exp (-t):ℂ))‖+
      ‖periodicExp z/(periodicExp z-(Real.exp t:ℂ))‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _≤(1/Real.pi)*(1/Real.sin z.re+1/Real.sin z.re) := mul_le_mul_of_nonneg_left (add_le_add (hbound _) (hbound _)) (by positivity)
    _=_ := by ring

theorem stripWindowKernel_formula (t : ℝ) {z : ℂ} (hz : z∈comparisonHalfStrip) :
    stripWindowKernel t z=(Real.sinh t:ℂ)/((Real.pi:ℂ)*((Real.cosh t:ℂ)-Complex.cos z)) := by
  let w := periodicExp z
  have hw : w≠0 := Complex.exp_ne_zero _
  have hi := periodicExp_im_pos hz
  have hden (a : ℝ) : w-(a:ℂ)≠0 := by
    intro h
    have H := congrArg Complex.im h
    simp [w,Complex.sub_im] at H
    linarith
  have he : (Real.exp (-t):ℂ)*(Real.exp t:ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Real.exp_add,neg_add_cancel,Real.exp_zero,Complex.ofReal_one]
  have hsum : (Real.exp (-t):ℂ)+(Real.exp t:ℂ)=2*(Real.cosh t:ℂ) := by
    rw [Real.cosh_eq]
    push_cast
    ring
  have hdiff : (Real.exp t:ℂ)-(Real.exp (-t):ℂ)=2*(Real.sinh t:ℂ) := by
    rw [Real.sinh_eq]
    push_cast
    ring
  have hcos : w+w⁻¹=2*Complex.cos z := by
    rw [Complex.cos]
    unfold w periodicExp
    rw [←Complex.exp_neg]
    ring
  have hprod : (w-(Real.exp (-t):ℂ))*(w-(Real.exp t:ℂ))=
      -2*w*((Real.cosh t:ℂ)-Complex.cos z) := by
    field_simp [hw] at hcos
    linear_combination he-w*hsum+hcos
  have hc : (Real.cosh t:ℂ)-Complex.cos z≠0 := by
    intro h
    rw [h,mul_zero] at hprod
    exact mul_ne_zero (hden _) (hden _) hprod
  unfold stripWindowKernel
  change (1/(Real.pi:ℝ))*(w/(w-(Real.exp (-t):ℂ))-w/(w-(Real.exp t:ℂ)))=_
  rw [div_sub_div _ _ (hden _) (hden _),hprod]
  rw [show w*(w-(Real.exp t:ℂ))-(w-(Real.exp (-t):ℂ))*w= -w*((Real.exp t:ℂ)-(Real.exp (-t):ℂ)) by ring,hdiff]
  field_simp [hw,hc,show (Real.pi:ℂ)≠0 from by exact_mod_cast Real.pi_ne_zero]

end R552
