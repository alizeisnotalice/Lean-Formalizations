module
public import R552.ActualStripWindowKernel
public import R552.ActualLargeExponentSector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_complex_cos_parts (z : ℂ) :
    (Complex.cos z).re=Real.cos z.re*Real.cosh z.im ∧
    (Complex.cos z).im= -Real.sin z.re*Real.sinh z.im := by
  rw [Complex.cos_eq,←Complex.ofReal_cos,←Complex.ofReal_cosh,←Complex.ofReal_sin,←Complex.ofReal_sinh]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,zero_add,add_zero,sub_zero,zero_sub,neg_mul,neg_neg]
  exact ⟨trivial,trivial⟩

theorem actual_largeSector_trig {x : ℝ} (hx0 : 3*Real.pi/4<x) (hx1 : x≤Real.pi) :
    0≤Real.sin x ∧ 0< -Real.cos x ∧ Real.sin x< -Real.cos x := by
  let a := Real.pi-x
  have ha : 0≤a := by unfold a; linarith
  have ha' : a<Real.pi/4 := by unfold a; linarith
  have hsa : 0≤Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hca : 0<Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hsincos : Real.sin a<Real.cos a := by
    have H := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤a) (by linarith [Real.pi_pos] : Real.pi/2-a≤Real.pi/2)
      (by linarith : a<Real.pi/2-a)
    rwa [Real.sin_pi_div_two_sub] at H
  have hsin : Real.sin x=Real.sin a := by unfold a; rw [Real.sin_pi_sub]
  have hcos : -Real.cos x=Real.cos a := by unfold a; rw [Real.cos_pi_sub]
  rw [hsin,hcos]
  exact ⟨hsa,hca,hsincos⟩

theorem actual_largeSector_denominator {z : ℂ} (hx : 3*Real.pi/4<z.re) (hx' : z.re≤Real.pi)
    (hy : 0≤z.im) {c : ℝ} (hc : 0<c) :
    0<((c:ℂ)-Complex.cos z).re ∧ 0≤((c:ℂ)-Complex.cos z).im ∧
    ((c:ℂ)-Complex.cos z).im<((c:ℂ)-Complex.cos z).re := by
  obtain ⟨hs,hc',hsc⟩ := actual_largeSector_trig hx hx'
  have hsh : 0≤Real.sinh z.im := Real.sinh_nonneg_iff.mpr hy
  have hch : 0<Real.cosh z.im := Real.cosh_pos _
  have hdiff : Real.sinh z.im<Real.cosh z.im := Real.sinh_lt_cosh _
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,(actual_complex_cos_parts z).1,(actual_complex_cos_parts z).2]
  have hcc : 0<(-Real.cos z.re)*Real.cosh z.im := mul_pos hc' hch
  have hbb : Real.sin z.re*Real.sinh z.im≤(-Real.cos z.re)*Real.cosh z.im :=
    (mul_le_mul_of_nonneg_right hsc.le hsh).trans (mul_le_mul_of_nonneg_left hdiff.le hc'.le)
  exact ⟨by linarith,by nlinarith [mul_nonneg hs hsh],by linarith⟩

theorem actual_largeSector_stripWindowKernel {z : ℂ} (hz : z∈comparisonHalfStrip) (hx : 3*Real.pi/4<z.re)
    (hy : 0≤z.im) {t : ℝ} (ht : 0<t) : StrictFourthCone (stripWindowKernel t z) := by
  rw [stripWindowKernel_formula t hz]
  have H := actual_largeSector_denominator hx hz.2.le hy (Real.cosh_pos t)
  have h := positive_real_over_upper_cone (div_pos (Real.sinh_pos_iff.mpr ht) Real.pi_pos) H.1 H.2.1 H.2.2
  rw [Complex.ofReal_div,div_div] at h
  exact h

theorem actual_largeSector_inverse_sine {z : ℂ} (hx : 3*Real.pi/4<z.re) (hx' : z.re≤Real.pi)
    (hy : 0≤z.im) :
    StrictFourthCone (1/(4*Complex.sin (z/2)^2)) := by
  have H := actual_largeSector_denominator hx hx' hy (by norm_num : (0:ℝ)<1)
  have h := positive_real_over_upper_cone (by norm_num : 0<(1/2:ℝ)) H.1 H.2.1 H.2.2
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_one,div_div] at h
  have hcos : Complex.cos z=1-2*Complex.sin (z/2)^2 := by
    have he := Complex.cos_two_mul (z/2)
    rw [show 2*(z/2)=z by ring] at he
    have hs := Complex.sin_sq_add_cos_sq (z/2)
    linear_combination he+2*hs
  rw [hcos] at h
  convert h using 1 <;> ring

end R552
