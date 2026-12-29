module
public import R532.ActualRWPolyWeighted

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def rwSchwartzDilation (f:SchwartzMap ℝ ℂ)(a:ℝ)(ha:0<a):SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ ℝ a⁻¹ (inv_ne_zero ha.ne')).toContinuousLinearEquiv) f

theorem rwSchwartzDilation_apply (f:SchwartzMap ℝ ℂ)(a:ℝ)(ha:0<a)(x:ℝ):
    rwSchwartzDilation f a ha x=f (x/a):=by
  change f (a⁻¹*x)=_
  rw [div_eq_mul_inv,mul_comm]

theorem rwSchwartz_fourier_dilation (f:SchwartzMap ℝ ℂ)(a:ℝ)(ha:0<a)(ξ:ℝ):
    (𝓕 (rwSchwartzDilation f a ha)) ξ=(a:ℂ)*(𝓕 f) (a*ξ):=by
  rw [←SchwartzMap.fourier_coe,←SchwartzMap.fourier_coe]
  simp only [Real.fourier_real_eq_integral_exp_smul,rwSchwartzDilation_apply,smul_eq_mul]
  let g:ℝ→ℂ:=fun y=>Complex.exp (((-2*Real.pi*y*(a*ξ):ℝ):ℂ)*Complex.I)*f y
  have H:(fun x:ℝ=>Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)*f (x/a))=
      fun x=>g (x/a):=by
    funext x
    dsimp[g]
    have he: -2*Real.pi*x*ξ= -2*Real.pi*(x/a)*(a*ξ):=by
      field_simp [ha.ne'] <;> ring
    rw [he]
  rw [H,Measure.integral_comp_div]
  rw [abs_of_pos ha]
  change (a:ℂ)*(∫ y,g y)=_
  rfl

theorem rwSchwartz_fourier_translate (f:SchwartzMap ℝ ℂ)(a ξ:ℝ):
    (𝓕 (f.compSubConstCLM ℂ a)) ξ=
      Complex.exp (((-2*Real.pi*a*ξ:ℝ):ℂ)*Complex.I)*(𝓕 f) ξ:=by
  rw [←SchwartzMap.fourier_coe,←SchwartzMap.fourier_coe]
  simp only [Real.fourier_real_eq_integral_exp_smul,SchwartzMap.compSubConstCLM_apply,smul_eq_mul]
  let g:ℝ→ℂ:=fun y=>Complex.exp (((-2*Real.pi*y*ξ:ℝ):ℂ)*Complex.I)*f y
  let c:=Complex.exp (((-2*Real.pi*a*ξ:ℝ):ℂ)*Complex.I)
  have H:(fun x:ℝ=>Complex.exp (((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I)*f (x-a))=
      fun x=>c*g (x-a):=by
    funext x
    dsimp[c,g]
    have he:((-2*Real.pi*x*ξ:ℝ):ℂ)*Complex.I=
      ((-2*Real.pi*a*ξ:ℝ):ℂ)*Complex.I+((-2*Real.pi*(x-a)*ξ:ℝ):ℂ)*Complex.I:=by
      push_cast
      ring
    rw [he,Complex.exp_add,mul_assoc]
  rw [H,integral_const_mul]
  change c*(∫x,g (x + -a))=c*(∫y,g y)
  rw [integral_add_right_eq_self]

def rwHighProfile (f g:SchwartzMap ℝ ℂ)(δ S:ℝ)(hδ:0<δ)(hS:0<S):
    SchwartzMap ℝ ℂ:=
  rwSchwartzDilation f δ hδ - ((1/S:ℝ):ℂ) • rwSchwartzDilation g (S*δ) (mul_pos hS hδ)

theorem rwHighProfile_apply (f g:SchwartzMap ℝ ℂ)(δ S:ℝ)(hδ:0<δ)(hS:0<S)(x:ℝ):
    rwHighProfile f g δ S hδ hS x=f (x/δ)-((1/S:ℝ):ℂ)*g (x/(S*δ)):=by
  simp [rwHighProfile,rwSchwartzDilation_apply,smul_eq_mul]

theorem rwHighProfile_fourier (f g:SchwartzMap ℝ ℂ)(δ S:ℝ)(hδ:0<δ)(hS:0<S)(ξ:ℝ):
    (𝓕 (rwHighProfile f g δ S hδ hS)) ξ=
      (δ:ℂ)*((𝓕 f) (δ*ξ)-(𝓕 g) (S*(δ*ξ))) :=by
  rw [rwHighProfile,fourier_sub,fourier_smul]
  simp only [SchwartzMap.sub_apply,SchwartzMap.smul_apply,rwSchwartz_fourier_dilation,smul_eq_mul]
  rw [mul_assoc S δ ξ]
  push_cast
  field_simp [hS.ne'] <;> ring

theorem rwSchwartz_fourier_zero (f:SchwartzMap ℝ ℂ):
    (𝓕 f) 0=∫x,f x:=by
  rw [←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp

end
end R532
