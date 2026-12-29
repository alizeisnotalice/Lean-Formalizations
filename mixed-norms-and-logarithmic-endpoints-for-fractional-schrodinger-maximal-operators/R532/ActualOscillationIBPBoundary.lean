module
public import R532.ActualBesselSymmetric

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualOscillation_IBP_boundary {a b:ℝ}(hab:a≤b)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hNZ:∀x∈Icc a b,u x≠0)
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x):
    ∫x in a..b,A x*actualPhaseExp f x=
      ((-Complex.I)*(A b/(u b:ℂ)))*actualPhaseExp f b-
      ((-Complex.I)*(A a/(u a:ℂ)))*actualPhaseExp f a+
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
  rw [←hEq,hIBP]
  simp only [dW,neg_mul,intervalIntegral.integral_neg,sub_neg_eq_add,V,W]

theorem actualOscillation_IBP_boundary_norm {a b:ℝ}(hab:a≤b)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hNZ:∀x∈Icc a b,u x≠0)
    (A dA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x):
    ‖∫x in a..b,A x*actualPhaseExp f x‖≤
      ‖A b‖/|u b|+‖A a‖/|u a|+
      ∫x in a..b,‖dA x‖/|u x|+‖A x‖*|du x|/|u x|^2:=by
  let W:ℝ→ℂ:=fun x=>-Complex.I*(A x/(u x:ℂ))*actualPhaseExp f x
  let F:ℝ→ℂ:=fun x=>actualIBPAmplitude A dA u du x*actualPhaseExp f x
  let e:ℝ→ℝ:=fun x=>‖dA x‖/|u x|+‖A x‖*|du x|/|u x|^2
  have hE:ContinuousOn e (Icc a b):=
    (hdA.norm.div hu.abs (fun x hx=>abs_ne_zero.mpr (hNZ x hx))).add
      ((hA.norm.mul hdu.abs).div (hu.abs.pow 2) (fun x hx=>pow_ne_zero _ (abs_ne_zero.mpr (hNZ x hx))))
  have hF:ContinuousOn F (Icc a b):=(actualIBPAmplitude_continuousOn A dA u du hA hdA hu hdu hNZ).mul
    (actualPhaseExp_continuousOn hf)
  have hI:‖∫x in a..b,F x‖≤∫x in a..b,e x:=by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    apply intervalIntegral.integral_mono_on hab (hF.norm.intervalIntegrable_of_Icc hab) (hE.intervalIntegrable_of_Icc hab)
    intro x hx
    unfold F e actualIBPAmplitude
    rw [norm_mul,actualPhaseExp_norm,mul_one,norm_mul,Complex.norm_I,one_mul]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_div,norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hW(x:ℝ):‖W x‖=‖A x‖/|u x|:=by
    unfold W
    rw [norm_mul,actualPhaseExp_norm,mul_one,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
  rw [actualOscillation_IBP_boundary hab f u du hf hu hdu hfD huD hNZ A dA hA hdA hDA]
  change ‖W b-W a+∫x in a..b,F x‖≤_
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq (by rw [hW,hW])) hI)

end
end R532
