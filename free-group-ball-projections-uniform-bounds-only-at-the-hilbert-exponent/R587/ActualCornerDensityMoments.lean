module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerPoissonMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Polynomial
open Polynomial.Chebyshev

-- R587.cornerDensity is defined in the literal public mathematical vocabulary.

theorem cornerDensity_nonneg {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(θ:ℝ):0≤cornerDensity σ θ:=by
  unfold cornerDensity
  have H:=cornerDensityDen_pos hσ hσ1 θ
  positivity

theorem cornerDensity_cont {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1):Continuous (cornerDensity σ):=by
  unfold cornerDensity
  exact continuous_const.mul (Real.continuous_sin.pow 2) |>.div (cornerDensityDen_cont σ)
    (fun θ=>(cornerDensityDen_pos hσ hσ1 θ).ne')

theorem cornerDensityDen_formula (σ θ:ℝ):
    cornerDensityDen σ θ=1+σ^2-2*σ*Real.cos (2*θ):=by
  have H:Complex.normSq (toeplitzPhase (2*θ))=1:=by rw [Complex.normSq_eq_norm_sq,toeplitzPhase_norm];norm_num
  unfold cornerDensityDen
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im] at H ⊢
  have hr:(toeplitzPhase (2*θ)).re=Real.cos (2*θ):=by
    unfold toeplitzPhase
    rw [Complex.exp_re]
    simp [Complex.mul_im]
  rw [←hr]
  nlinarith [congrArg (fun x:ℝ=>σ^2*x) H]

theorem cornerDensityDen_reflect (σ θ:ℝ):cornerDensityDen σ (Real.pi-θ)=cornerDensityDen σ θ:=by
  rw [cornerDensityDen_formula,cornerDensityDen_formula,show 2*(Real.pi-θ)=-(2*θ)+2*Real.pi by ring,
    Real.cos_add_two_pi,Real.cos_neg]

theorem cornerPoisson_odd_integral {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(j:ℕ):
    ∫θ in (0:ℝ)..Real.pi, Real.cos ((2*(j:ℝ)+1)*θ)/cornerDensityDen σ θ=0:=by
  let f:=fun θ:ℝ=>Real.cos ((2*(j:ℝ)+1)*θ)/cornerDensityDen σ θ
  have H:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi) f Real.pi
  rw [sub_self,sub_zero] at H
  have he:∀θ,f (Real.pi-θ)=-f θ:=by
    intro θ
    unfold f
    rw [cornerDensityDen_reflect,show (2*(j:ℝ)+1)*(Real.pi-θ)=((2*j+1:ℕ):ℝ)*Real.pi-(2*(j:ℝ)+1)*θ by push_cast;ring,
      Real.cos_nat_mul_pi_sub,pow_add,pow_mul]
    norm_num
    ring
  simp_rw [he] at H
  rw [intervalIntegral.integral_neg] at H
  linarith

theorem cornerDensity_U_kernel {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ)(θ:ℝ):
    cornerDensity σ θ*(U ℝ (n:ℤ)).eval (Real.cos θ)=
      ((1+σ)/Real.pi)*(Real.cos ((n:ℝ)*θ)/cornerDensityDen σ θ-
        Real.cos (((n:ℝ)+2)*θ)/cornerDensityDen σ θ):=by
  have hu:=U_real_cos θ (n:ℤ)
  push_cast at hu
  have hTrig:2*Real.sin θ*Real.sin (((n:ℝ)+1)*θ)=
      Real.cos ((n:ℝ)*θ)-Real.cos (((n:ℝ)+2)*θ):=by
    have h₁:Real.cos (((n:ℝ)+1)*θ-θ)=Real.cos ((n:ℝ)*θ):=by congr 1;ring
    have h₂:Real.cos (((n:ℝ)+1)*θ+θ)=Real.cos (((n:ℝ)+2)*θ):=by congr 1;ring
    rw [←h₁,←h₂,Real.cos_sub,Real.cos_add]
    ring
  unfold cornerDensity
  rw [show 2*(1+σ)/Real.pi * Real.sin θ^2 / cornerDensityDen σ θ * (U ℝ (n:ℤ)).eval (Real.cos θ)=
    (1+σ)/Real.pi * (2*Real.sin θ*((U ℝ (n:ℤ)).eval (Real.cos θ)*Real.sin θ))/cornerDensityDen σ θ by ring,
    hu,hTrig]
  ring

theorem cornerDensity_U_integral_formula {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(n:ℕ):
    ∫θ in (0:ℝ)..Real.pi,cornerDensity σ θ*(U ℝ (n:ℤ)).eval (Real.cos θ)=
      ((1+σ)/Real.pi)*((∫θ in (0:ℝ)..Real.pi,Real.cos ((n:ℝ)*θ)/cornerDensityDen σ θ)-
        (∫θ in (0:ℝ)..Real.pi,Real.cos (((n:ℝ)+2)*θ)/cornerDensityDen σ θ)):=by
  simp_rw [cornerDensity_U_kernel hσ hσ1]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub]
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div (cornerDensityDen_cont σ) (fun θ=>(cornerDensityDen_pos hσ hσ1 θ).ne')).intervalIntegrable _ _
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div (cornerDensityDen_cont σ) (fun θ=>(cornerDensityDen_pos hσ hσ1 θ).ne')).intervalIntegrable _ _

theorem cornerDensity_U_even {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(j:ℕ):
    ∫θ in (0:ℝ)..Real.pi,cornerDensity σ θ*(U ℝ ((2*j:ℕ):ℤ)).eval (Real.cos θ)=σ^j:=by
  rw [cornerDensity_U_integral_formula hσ hσ1]
  push_cast
  rw [cornerPoisson_even_integral hσ hσ1,show 2*(j:ℝ)+2=2*((j+1:ℕ):ℝ) by push_cast;ring,
    cornerPoisson_even_integral hσ hσ1,pow_succ]
  have hDen:1-σ^2≠0:=by nlinarith [mul_nonneg hσ (sub_nonneg.mpr hσ1.le)]
  field_simp [Real.pi_ne_zero,hDen]
  ring

theorem cornerDensity_U_odd {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1)(j:ℕ):
    ∫θ in (0:ℝ)..Real.pi,cornerDensity σ θ*(U ℝ ((2*j+1:ℕ):ℤ)).eval (Real.cos θ)=0:=by
  rw [cornerDensity_U_integral_formula hσ hσ1]
  push_cast
  rw [cornerPoisson_odd_integral hσ hσ1,show 2*(j:ℝ)+1+2=2*((j+1:ℕ):ℝ)+1 by push_cast;ring,
    cornerPoisson_odd_integral hσ hσ1,sub_zero,mul_zero]

theorem cornerDensity_integral_one {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1):
    ∫θ in (0:ℝ)..Real.pi,cornerDensity σ θ=1:=by
  simpa using cornerDensity_U_even hσ hσ1 0

end R587
