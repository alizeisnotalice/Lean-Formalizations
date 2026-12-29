module
public import R532.ActualOscillationAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualIBPAmplitude (A dA:ℝ→ℂ)(u du:ℝ→ℝ)(x:ℝ):ℂ:=
  Complex.I*(dA x/(u x:ℂ)-A x*(du x:ℂ)/(u x:ℂ)^2)

theorem actualIBPAmplitude_continuousOn {a b:ℝ}
    (A dA:ℝ→ℂ)(u du:ℝ→ℝ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hu:ContinuousOn u (Icc a b))(hdu:ContinuousOn du (Icc a b))
    (hNZ:∀x∈Icc a b,u x≠0):
    ContinuousOn (actualIBPAmplitude A dA u du) (Icc a b):=by
  unfold actualIBPAmplitude
  have hU:=Complex.continuous_ofReal.comp_continuousOn hu
  have hDU:=Complex.continuous_ofReal.comp_continuousOn hdu
  have hC(x)(hx:x∈Icc a b):(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hNZ x hx)
  exact continuousOn_const.mul ((hdA.div hU hC).sub ((hA.mul hDU).div (hU.pow 2)
    (fun x hx=>pow_ne_zero _ (hC x hx))))

/-- Actual nonstationary one-step integration by parts with zero
boundary data. The amplitude is the true differentiated quotient. -/
theorem actualOscillation_IBP {a b:ℝ}(hab:a≤b)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hNZ:∀x∈Icc a b,u x≠0)
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)(hAa:A a=0)(hAb:A b=0):
    ∫x in a..b,A x*actualPhaseExp f x=
      ∫x in a..b,actualIBPAmplitude A dA u du x*actualPhaseExp f x:=by
  let W:ℝ→ℂ:=fun x=>-Complex.I*(A x/(u x:ℂ))
  let dW:ℝ→ℂ:=fun x=>-(actualIBPAmplitude A dA u du x)
  let V:=actualPhaseExp f
  let dV:ℝ→ℂ:=fun x=>(u x:ℂ)*Complex.I*V x
  have hU:=Complex.continuous_ofReal.comp_continuousOn hu
  have hC(x)(hx:x∈Icc a b):(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hNZ x hx)
  have hW:ContinuousOn W (Icc a b):=continuousOn_const.mul (hA.div hU hC)
  have hdW:ContinuousOn dW (Icc a b):=(actualIBPAmplitude_continuousOn A dA u du hA hdA hu hdu hNZ).neg
  have hV:=actualPhaseExp_continuousOn hf
  have hdV:ContinuousOn dV (Icc a b):=(hU.mul continuousOn_const).mul hV
  have hDW(x)(hx:x∈Icc a b):HasDerivAt W (dW x) x:=by
    have H:=(((hDA x hx).div (huD x hx).ofReal_comp (hC x hx))).const_mul (-Complex.I)
    convert H using 1
    unfold dW actualIBPAmplitude
    field_simp [hC x hx] <;> ring
  have hDV(x)(hx:x∈Icc a b):HasDerivAt V (dV x) x:=actualPhaseExp_hasDeriv (hfD x hx)
  have hIBP:∫ x in a..b,W x*dV x=W b*V b-W a*V a-∫x in a..b,dW x*V x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hab] using hW
    · simpa [uIcc_of_le hab] using hV
    · rw [min_eq_left hab,max_eq_right hab]; exact fun x hx=>hDW x (Ioo_subset_Icc_self hx)
    · rw [min_eq_left hab,max_eq_right hab]; exact fun x hx=>hDV x (Ioo_subset_Icc_self hx)
    · exact hdW.intervalIntegrable_of_Icc hab
    · exact hdV.intervalIntegrable_of_Icc hab
  have hEq:(∫x in a..b,W x*dV x)=∫x in a..b,A x*V x:=by
    apply intervalIntegral.integral_congr
    intro x hx
    have hX:x∈Icc a b:=by simpa [uIcc_of_le hab] using hx
    change -Complex.I*(A x/(u x:ℂ))*((u x:ℂ)*Complex.I*V x)=A x*V x
    calc
      _= (A x*((u x:ℂ)⁻¹*(u x:ℂ)))*(-(Complex.I*Complex.I))*V x:=by
        rw [div_eq_mul_inv];ring
      _=A x*V x:=by rw [inv_mul_cancel₀ (hC x hX),Complex.I_mul_I,neg_neg,mul_one,mul_one]
  have hWa:W a=0:=by unfold W;rw [hAa,zero_div,mul_zero]
  have hWb:W b=0:=by unfold W;rw [hAb,zero_div,mul_zero]
  rw [←hEq,hIBP,hWa,hWb,zero_mul,zero_mul,sub_self,zero_sub]
  simp only [dW,neg_mul,intervalIntegral.integral_neg,neg_neg,V]

def actualIBPAmplitude_deriv (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)(x:ℝ):ℂ:=
  Complex.I*(ddA x/(u x:ℂ)-2*dA x*(du x:ℂ)/(u x:ℂ)^2-
    A x*(ddu x:ℂ)/(u x:ℂ)^2+2*A x*(du x:ℂ)^2/(u x:ℂ)^3)

theorem actualIBPAmplitude_hasDeriv {x:ℝ}(A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)
    (hA:HasDerivAt A (dA x) x)(hdA:HasDerivAt dA (ddA x) x)
    (hu:HasDerivAt u (du x) x)(hdu:HasDerivAt du (ddu x) x)(hNZ:u x≠0):
    HasDerivAt (actualIBPAmplitude A dA u du) (actualIBPAmplitude_deriv A dA ddA u du ddu x) x:=by
  have hC:(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hNZ
  have H:=((hdA.div hu.ofReal_comp hC).sub
    ((hA.mul hdu.ofReal_comp).div (hu.ofReal_comp.mul hu.ofReal_comp) (mul_ne_zero hC hC))).const_mul Complex.I
  convert H using 1
  · funext y; simp [actualIBPAmplitude,Pi.div_apply,Pi.mul_apply,Pi.sub_apply,pow_two]
  · unfold actualIBPAmplitude_deriv
    simp only [Pi.mul_apply]
    field_simp [hC]
    ring

theorem actualIBPAmplitude_deriv_continuousOn {a b:ℝ}
    (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)
    (hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))(hddA:ContinuousOn ddA (Icc a b))
    (hu:ContinuousOn u (Icc a b))(hdu:ContinuousOn du (Icc a b))(hddu:ContinuousOn ddu (Icc a b))
    (hNZ:∀x∈Icc a b,u x≠0):
    ContinuousOn (actualIBPAmplitude_deriv A dA ddA u du ddu) (Icc a b):=by
  unfold actualIBPAmplitude_deriv
  have hU:=Complex.continuous_ofReal.comp_continuousOn hu
  have hDU:=Complex.continuous_ofReal.comp_continuousOn hdu
  have hDDU:=Complex.continuous_ofReal.comp_continuousOn hddu
  have hC(x)(hx:x∈Icc a b):(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (hNZ x hx)
  have h2:=fun x hx=>pow_ne_zero 2 (hC x hx)
  have h3:=fun x hx=>pow_ne_zero 3 (hC x hx)
  exact continuousOn_const.mul ((((hddA.div hU hC).sub
    ((continuousOn_const.mul hdA).mul hDU |>.div (hU.pow 2) h2)).sub
    ((hA.mul hDDU).div (hU.pow 2) h2)).add (((continuousOn_const.mul hA).mul (hDU.pow 2)).div (hU.pow 3) h3))

def actualIBPTwiceAmplitude (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)(x:ℝ):ℂ:=
  -(ddA x/(u x:ℂ)^2-3*dA x*(du x:ℂ)/(u x:ℂ)^3-
    A x*(ddu x:ℂ)/(u x:ℂ)^3+3*A x*(du x:ℂ)^2/(u x:ℂ)^4)

theorem actualIBPAmplitude_twice_eq (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)(x:ℝ)(hNZ:u x≠0):
    actualIBPAmplitude (actualIBPAmplitude A dA u du)
      (actualIBPAmplitude_deriv A dA ddA u du ddu) u du x=
        actualIBPTwiceAmplitude A dA ddA u du ddu x:=by
  have hC:(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hNZ
  unfold actualIBPAmplitude actualIBPAmplitude_deriv actualIBPTwiceAmplitude
  field_simp [hC]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem actualOscillation_IBP_twice {a b:ℝ}(hab:a≤b)
    (f u du ddu:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hddu:ContinuousOn ddu (Icc a b))
    (hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hduD:∀x∈Icc a b,HasDerivAt du (ddu x) x)
    (hNZ:∀x∈Icc a b,u x≠0)
    (A dA ddA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hddA:ContinuousOn ddA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)(hdDA:∀x∈Icc a b,HasDerivAt dA (ddA x) x)
    (hAa:A a=0)(hAb:A b=0)(hdAa:dA a=0)(hdAb:dA b=0):
    ∫x in a..b,A x*actualPhaseExp f x=
      ∫x in a..b,actualIBPTwiceAmplitude A dA ddA u du ddu x*actualPhaseExp f x:=by
  rw [actualOscillation_IBP hab f u du hf hu hdu hfD huD hNZ A dA hA hdA hDA hAa hAb]
  rw [actualOscillation_IBP hab f u du hf hu hdu hfD huD hNZ
    (actualIBPAmplitude A dA u du) (actualIBPAmplitude_deriv A dA ddA u du ddu)
    (actualIBPAmplitude_continuousOn A dA u du hA hdA hu hdu hNZ)
    (actualIBPAmplitude_deriv_continuousOn A dA ddA u du ddu hA hdA hddA hu hdu hddu hNZ)
    (fun x hx=>actualIBPAmplitude_hasDeriv A dA ddA u du ddu (hDA x hx) (hdDA x hx) (huD x hx) (hduD x hx) (hNZ x hx))
    (by simp [actualIBPAmplitude,hAa,hdAa]) (by simp [actualIBPAmplitude,hAb,hdAb])]
  apply intervalIntegral.integral_congr
  intro x hx
  change actualIBPAmplitude (actualIBPAmplitude A dA u du) (actualIBPAmplitude_deriv A dA ddA u du ddu) u du x*actualPhaseExp f x=actualIBPTwiceAmplitude A dA ddA u du ddu x*actualPhaseExp f x
  rw [actualIBPAmplitude_twice_eq A dA ddA u du ddu x (hNZ x (by simpa [uIcc_of_le hab] using hx))]

end
end R532
