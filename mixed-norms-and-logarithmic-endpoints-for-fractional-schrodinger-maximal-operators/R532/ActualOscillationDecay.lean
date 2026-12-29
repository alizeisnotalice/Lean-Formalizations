module
public import R532.ActualOscillationNonstationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem actualIBPTwice_norm (A dA ddA:ℝ→ℂ)(u du ddu:ℝ→ℝ)(x:ℝ)
    {lam K M:ℝ}(hlam:0<lam)(hK:0≤K)(hM:0≤M)
    (hu:lam≤|u x|)(hdu:|du x|≤K)(hddu:|ddu x|≤K)
    (hA:‖A x‖≤M)(hdA:‖dA x‖≤M)(hddA:‖ddA x‖≤M):
    ‖actualIBPTwiceAmplitude A dA ddA u du ddu x‖≤
      M/lam^2+3*M*K/lam^3+M*K/lam^3+3*M*K^2/lam^4:=by
  let B₀:=ddA x/(u x:ℂ)^2
  let B₁:ℂ:=3*dA x*(du x:ℂ)/(u x:ℂ)^3
  let B₂:=A x*(ddu x:ℂ)/(u x:ℂ)^3
  let B₃:ℂ:=3*A x*(du x:ℂ)^2/(u x:ℂ)^4
  have hU:0 < |u x|:=hlam.trans_le hu
  have hB₀:‖B₀‖≤M/lam^2:=by
    unfold B₀
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right hddA (by positivity)).trans (div_le_div_of_nonneg_left hM (by positivity) (pow_le_pow_left₀ hlam.le hu 2))
  have hB₁:‖B₁‖≤3*M*K/lam^3:=by
    unfold B₁
    rw [norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    refine (div_le_div_of_nonneg_right ?_ (show 0≤|u x|^3 by positivity)).trans
      (div_le_div_of_nonneg_left (show 0≤3*M*K by positivity) (by positivity) (pow_le_pow_left₀ hlam.le hu 3))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdA (by norm_num)) hdu (abs_nonneg _) (by positivity)
  have hB₂:‖B₂‖≤M*K/lam^3:=by
    unfold B₂
    rw [norm_div,norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact (div_le_div_of_nonneg_right (mul_le_mul hA hddu (abs_nonneg _) hM) (show 0≤|u x|^3 by positivity)).trans
      (div_le_div_of_nonneg_left (mul_nonneg hM hK) (by positivity) (pow_le_pow_left₀ hlam.le hu 3))
  have hB₃:‖B₃‖≤3*M*K^2/lam^4:=by
    unfold B₃
    rw [norm_div,norm_pow,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    refine (div_le_div_of_nonneg_right ?_ (show 0≤|u x|^4 by positivity)).trans
      (div_le_div_of_nonneg_left (show 0≤3*M*K^2 by positivity) (by positivity) (pow_le_pow_left₀ hlam.le hu 4))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdu 2) (by positivity) (by positivity)
  change ‖-(B₀-B₁-B₂+B₃)‖≤_
  rw [norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
    ((add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
      (add_le_add (add_le_add (add_le_add hB₀ hB₁) hB₂) hB₃)))

theorem actualOscillation_nonstationary_decay {a b delta C M H:ℝ}(hab:a≤b)
    (hδ:0<delta)(hC:0≤C)(hM:0≤M)(hH:0<H)
    (f u du ddu:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hddu:ContinuousOn ddu (Icc a b))
    (hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hduD:∀x∈Icc a b,HasDerivAt du (ddu x) x)
    (hLower:∀x∈Icc a b,delta*H≤|u x|)(hUpper:∀x∈Icc a b,|du x|≤C*H∧|ddu x|≤C*H)
    (A dA ddA:ℝ→ℂ)(hA:ContinuousOn A (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hddA:ContinuousOn ddA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt A (dA x) x)(hdDA:∀x∈Icc a b,HasDerivAt dA (ddA x) x)
    (hAa:A a=0)(hAb:A b=0)(hdAa:dA a=0)(hdAb:dA b=0)
    (hNorm:∀x∈Icc a b,‖A x‖≤M∧‖dA x‖≤M∧‖ddA x‖≤M):
    ‖∫x in a..b,A x*actualPhaseExp f x‖≤
      (b-a)*M*(delta⁻¹^2+4*C*delta⁻¹^3+3*C^2*delta⁻¹^4)/H^2:=by
  have hNZ(x)(hx:x∈Icc a b):u x≠0:=by
    intro h
    have H':=hLower x hx
    rw [h,abs_zero] at H'
    exact (not_lt_of_ge H') (mul_pos hδ hH)
  rw [actualOscillation_IBP_twice hab f u du ddu hf hu hdu hddu hfD huD hduD hNZ
    A dA ddA hA hdA hddA hDA hdDA hAa hAb hdAa hdAb]
  let K:=M/(delta*H)^2+3*M*(C*H)/(delta*H)^3+M*(C*H)/(delta*H)^3+3*M*(C*H)^2/(delta*H)^4
  have hBound(x)(hx:x∈uIoc a b):‖actualIBPTwiceAmplitude A dA ddA u du ddu x*actualPhaseExp f x‖≤K:=by
    have hX:x∈Icc a b:=by rw [uIoc_of_le hab] at hx;exact Ioc_subset_Icc_self hx
    rw [norm_mul,actualPhaseExp_norm,mul_one]
    exact actualIBPTwice_norm A dA ddA u du ddu x (mul_pos hδ hH) (mul_nonneg hC hH.le) hM
      (hLower x hX) (hUpper x hX).1 (hUpper x hX).2 (hNorm x hX).1 (hNorm x hX).2.1 (hNorm x hX).2.2
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hBound).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  unfold K
  field_simp [hδ.ne',hH.ne']
  ring

end
end R532
