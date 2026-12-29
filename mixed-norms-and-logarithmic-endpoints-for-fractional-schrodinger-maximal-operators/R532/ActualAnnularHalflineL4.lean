module
public import R532.ActualAnnularHalflineOrthogonal

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate InnerProductSpace
noncomputable section

theorem lineInv_square_memLp {f:ℝ→ℂ}(hf:MemLp f 2)(hf1:Integrable f):
    MemLp (fun x=>(𝓕⁻ f x)^2) 2:=by
  let H:=lineConvolution_memLp hf hf hf1 hf1
  refine MemLp.ae_eq ?_ (Lp.memLp (𝓕⁻ (H.toLp _):LineL2))
  filter_upwards [lineInv_toLp H (lineConvolution_integrable hf1 hf1)] with x hx
  simpa only [lineConvolution_fourierInv hf1 hf1,pow_two] using hx

theorem lineInv_fourth_integrable {f:ℝ→ℂ}(hf:MemLp f 2)(hf1:Integrable f):
    Integrable (fun x=>‖𝓕⁻ f x‖^4):=by
  have H:=lineInv_square_memLp hf hf1
  have hI:Integrable (fun x=>‖(𝓕⁻ f x)^2‖^2):=(memLp_two_iff_integrable_sq_norm H.aestronglyMeasurable).mp H
  simpa [norm_pow,←pow_mul] using hI

theorem quartic_orthogonal_integral {u v:ℝ→ℂ}
    (hu:MemLp (fun x=>u x^2) 2)(hv:MemLp (fun x=>v x^2) 2)
    (horth:(∫x,conj (u x^2)*v x^2)=0):
    (∫x,‖u x^2-v x^2‖^2)=(∫x,‖u x‖^4)+(∫x,‖v x‖^4):=by
  have hU:Integrable (fun x=>‖u x^2‖^2):=(memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hV:Integrable (fun x=>‖v x^2‖^2):=(memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hI:Integrable (fun x=>conj (u x^2)*v x^2):=by
    have H:Integrable (fun x=>inner ℂ (u x^2) (v x^2)):=by
      apply Integrable.congr (L2.integrable_inner (𝕜:=ℂ) (hu.toLp _) (hv.toLp _))
      filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
      rw[hx,hy]
    simpa [RCLike.inner_apply,mul_comm] using H
  have hR:Integrable (fun x=>(conj (u x^2)*v x^2).re):=hI.re
  have he:(fun x=>‖u x^2-v x^2‖^2)=
    fun x=>‖u x^2‖^2-2*(conj (u x^2)*v x^2).re+‖v x^2‖^2:=by
    funext x
    rw[norm_sub_sq (𝕜:=ℂ)]
    have h:inner ℂ (u x^2) (v x^2)=conj (u x^2)*v x^2:=by simp only [RCLike.inner_apply];ring
    rw[h]
    rfl
  rw[he]
  have hS:Integrable (fun x=>‖u x^2‖^2-2*(conj (u x^2)*v x^2).re):=hU.sub (hR.const_mul 2)
  calc
    _ = (∫ x,‖u x^2‖^2-2*(conj (u x^2)*v x^2).re)+(∫x,‖v x^2‖^2):=integral_add hS hV
    _ = (∫ x,‖u x^2‖^2)-(∫x,2*(conj (u x^2)*v x^2).re)+(∫x,‖v x^2‖^2):=by rw[integral_sub hU (hR.const_mul 2)]
    _ = _ :=by
      rw[integral_const_mul]
      have hZ:(∫x,(conj (u x^2)*v x^2).re)=0:=by
        have H:=integral_re hI
        rw[horth] at H
        exact H
      rw[hZ]
      simp [norm_pow,←pow_mul]


theorem quartic_scalar_bound (a b c:ℝ)(ha:0≤a)(hb:0≤b)(hc:0≤c)
    (h:a+b≤2*Real.sqrt c*(Real.sqrt a+Real.sqrt b)):a+b≤8*c:=by
  have hsa:=Real.sq_sqrt ha
  have hsb:=Real.sq_sqrt hb
  have hsc:=Real.sq_sqrt hc
  have hsum:(Real.sqrt a+Real.sqrt b)^2≤2*(a+b):=by nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b)]
  have h2: (a+b)^2≤(2*Real.sqrt c*(Real.sqrt a+Real.sqrt b))^2:=pow_le_pow_left₀ (by positivity) h 2
  have h3:=mul_le_mul_of_nonneg_left hsum (show 0≤4*c by positivity)
  have h4:(a+b)^2≤8*c*(a+b):=by nlinarith
  by_cases hab:a+b=0
  · simp [hab,hc]
  · exact le_of_not_gt fun H=>by
      have :=mul_lt_mul_of_pos_right H (show 0<a+b by positivity)
      nlinarith

end
end R532.CFJLZSelection
