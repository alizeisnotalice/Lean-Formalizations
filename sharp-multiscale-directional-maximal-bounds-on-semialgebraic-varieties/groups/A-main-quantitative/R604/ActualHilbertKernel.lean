module
public import R604.ActualHilbertPoisson

@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal FourierTransform
noncomputable section

theorem conjugateFourier_split {a:ℝ} (ha:0<a) (x:ℝ) :
    (𝓕⁻ (conjugateSymbol a)) x=
      Complex.I/(laplaceCoeff a x) - Complex.I/(laplaceCoeff a (-x)) := by
  let f:ℝ→ℂ:=fun ξ=>Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*conjugateSymbol a ξ
  have hEq:(𝓕⁻ (conjugateSymbol a)) x=∫ξ,f ξ:=by
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [f,smul_eq_mul]
    congr 2
    push_cast
    ring
  have hP:∀ξ∈Ioi (0:ℝ),f ξ=(-Complex.I)*Complex.exp (-laplaceCoeff a (-x)*ξ):=by
    intro ξ hξ
    have hξ':0<ξ:=hξ
    have hE:Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*poissonSymbol a ξ=Complex.exp (-laplaceCoeff a (-x)*ξ):=by
      unfold poissonSymbol laplaceCoeff
      rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_pos hξ']
      congr 1
      simp
      ring
    simp only [f,conjugateSymbol,hilbertSymbol,if_neg (not_le.mpr hξ'),←mul_assoc,hE]
    ring
  have hN:∀ξ∈Iic (0:ℝ),f ξ=Complex.I*Complex.exp (laplaceCoeff a x*ξ):=by
    intro ξ hξ
    have hξ':ξ≤0:=hξ
    have hE:Complex.exp (2*Real.pi*Complex.I*(ξ:ℂ)*x)*poissonSymbol a ξ=Complex.exp (laplaceCoeff a x*ξ):=by
      unfold poissonSymbol laplaceCoeff
      rw [Complex.ofReal_exp,←Complex.exp_add,abs_of_nonpos hξ']
      congr 1
      simp
      ring
    simp only [f,conjugateSymbol,hilbertSymbol,if_pos hξ',←mul_assoc,hE]
    ring
  have hR:0<(laplaceCoeff a x).re:=by rw [laplaceCoeff_re];positivity
  have hL:(-laplaceCoeff a (-x)).re<0:=by rw [Complex.neg_re,laplaceCoeff_re];nlinarith [mul_pos Real.pi_pos ha]
  have hiN:IntegrableOn f (Iic 0):=by
    have hi:IntegrableOn (fun ξ:ℝ=>Complex.I*Complex.exp (laplaceCoeff a x*ξ)) (Iic 0):=(integrableOn_exp_mul_complex_Iic hR 0).const_mul Complex.I
    exact hi.congr_fun (fun ξ hξ=>(hN ξ hξ).symm) measurableSet_Iic
  have hiP:IntegrableOn f (Ioi 0):=by
    have hi:IntegrableOn (fun ξ:ℝ=>(-Complex.I)*Complex.exp (-laplaceCoeff a (-x)*ξ)) (Ioi 0):=(integrableOn_exp_mul_complex_Ioi hL 0).const_mul (-Complex.I)
    exact hi.congr_fun (fun ξ hξ=>(hP ξ hξ).symm) measurableSet_Ioi
  rw [hEq,←intervalIntegral.integral_Iic_add_Ioi hiN hiP,
    setIntegral_congr_fun measurableSet_Iic hN,setIntegral_congr_fun measurableSet_Ioi hP,
    integral_const_mul,integral_const_mul,integral_exp_mul_complex_Iic hR,integral_exp_mul_complex_Ioi hL]
  simp [div_eq_mul_inv,sub_eq_add_neg,mul_assoc]

theorem laplaceCoeff_ne_zero {a:ℝ} (ha:0<a) (x:ℝ):laplaceCoeff a x≠0:=by
  intro H
  have h:=laplaceCoeff_re a x
  rw [H,Complex.zero_re] at h
  linarith [mul_pos Real.pi_pos ha]

theorem laplace_complex_denom (a x:ℝ) :
    ((a:ℂ)+x*Complex.I)*((a:ℂ)-x*Complex.I)=((a^2+x^2:ℝ):ℂ) := by
  push_cast
  linear_combination -(x:ℂ)^2*Complex.I_sq

theorem laplace_inverse {a:ℝ} (ha:0<a) (x:ℝ) :
    1/laplaceCoeff a x=((a:ℂ)-x*Complex.I)/(2*Real.pi*((a:ℂ)^2+(x:ℂ)^2)) := by
  have hD:((a^2+x^2:ℝ):ℂ)≠0:=by
    exact_mod_cast (show a^2+x^2≠0 by positivity)
  push_cast at hD
  have h1:=laplaceCoeff_ne_zero ha x
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have h2:2*(Real.pi:ℂ)*((a:ℂ)^2+(x:ℂ)^2)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) hπ) hD
  apply (div_eq_div_iff h1 h2).mpr
  have hd:((a:ℂ)+x*Complex.I)*((a:ℂ)-x*Complex.I)=(a:ℂ)^2+(x:ℂ)^2:=by
    simpa only [Complex.ofReal_add,Complex.ofReal_pow] using laplace_complex_denom a x
  unfold laplaceCoeff
  linear_combination -2*(Real.pi:ℂ)*hd

theorem poissonFourier_actual {a:ℝ} (ha:0<a) (x:ℝ) :
    (𝓕⁻ (poissonSymbol a)) x=poissonKernel a x:=by
  rw [poissonFourier_split ha,laplace_inverse ha,laplace_inverse ha]
  unfold poissonKernel
  push_cast
  rw [show (- (x:ℂ))^2=(x:ℂ)^2 by ring,←add_div]
  rw [show (a:ℂ)-x*Complex.I+((a:ℂ)-(-x)*Complex.I)=2*a by ring]
  have hD:((a^2+x^2:ℝ):ℂ)≠0:=by
    exact_mod_cast (show a^2+x^2≠0 by positivity)
  push_cast at hD
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ,hD] <;> ring

theorem conjugateFourier_actual {a:ℝ} (ha:0<a) (x:ℝ) :
    (𝓕⁻ (conjugateSymbol a)) x=conjugateKernel a x:=by
  rw [conjugateFourier_split ha,show Complex.I/laplaceCoeff a x=Complex.I*(1/laplaceCoeff a x) by ring,
    show Complex.I/laplaceCoeff a (-x)=Complex.I*(1/laplaceCoeff a (-x)) by ring,
    laplace_inverse ha,laplace_inverse ha]
  unfold conjugateKernel
  push_cast
  rw [show (-(x:ℂ))^2=(x:ℂ)^2 by ring, ←mul_sub, ←sub_div]
  have hN:Complex.I*((a:ℂ)-x*Complex.I-((a:ℂ)-(-x)*Complex.I))=2*x:=by
    linear_combination -2*(x:ℂ)*Complex.I_sq
  rw [←mul_div_assoc,hN]
  have hD:((a^2+x^2:ℝ):ℂ)≠0:=by exact_mod_cast (show a^2+x^2≠0 by positivity)
  push_cast at hD
  have hπ:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [hπ,hD] <;> ring

end
end R604
