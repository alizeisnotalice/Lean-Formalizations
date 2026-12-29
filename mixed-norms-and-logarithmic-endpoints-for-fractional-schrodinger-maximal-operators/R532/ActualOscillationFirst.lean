module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualPhaseExp (f:ℝ→ℝ)(x:ℝ):ℂ:=Complex.exp ((f x:ℂ)*Complex.I)

theorem actualPhaseExp_norm (f:ℝ→ℝ)(x:ℝ):‖actualPhaseExp f x‖=1:=by
  unfold actualPhaseExp
  exact Complex.norm_exp_ofReal_mul_I _

theorem actualPhaseExp_hasDeriv {f:ℝ→ℝ}{x u:ℝ}(hf:HasDerivAt f u x):
    HasDerivAt (actualPhaseExp f) ((u:ℂ)*Complex.I*actualPhaseExp f x) x:=by
  unfold actualPhaseExp
  simpa only [mul_comm (Complex.exp ((f x:ℂ)*Complex.I))] using (hf.ofReal_comp.mul_const Complex.I).cexp

theorem actualPhaseExp_continuousOn {f:ℝ→ℝ}{E:Set ℝ}(hf:ContinuousOn f E):
    ContinuousOn (actualPhaseExp f) E:=by
  unfold actualPhaseExp
  exact Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn hf).mul continuousOn_const)

/-- A continuous differentiable real reciprocal with derivative of one
sign has variation equal to its endpoint displacement. -/
theorem actualReciprocal_variation {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (u du:ℝ→ℝ)(hu:ContinuousOn u (Icc a b))(hdu:ContinuousOn du (Icc a b))
    (hD:∀x∈Icc a b,HasDerivAt u (du x) x)
    (hLower:∀x∈Icc a b,lam≤|u x|)
    (hSign:(∀x∈Icc a b,0≤du x)∨(∀x∈Icc a b,du x≤0)):
    (∫x in a..b,|-du x/(u x)^2|)≤2/lam:=by
  let w:ℝ→ℝ:=fun x=>(u x)⁻¹
  let dw:ℝ→ℝ:=fun x=>-du x/(u x)^2
  have hNZ(x)(hx:x∈Icc a b):u x≠0:=by
    intro h
    have H:=hLower x hx
    rw [h,abs_zero] at H
    linarith
  have hw:ContinuousOn w (Icc a b):=hu.inv₀ hNZ
  have hdw:ContinuousOn dw (Icc a b):=hdu.neg.div (hu.pow 2) (fun x hx=>pow_ne_zero _ (hNZ x hx))
  have hDiff(x)(hx:x∈Icc a b):HasDerivAt w (dw x) x:=(hD x hx).inv (hNZ x hx)
  have hFTC:∫ x in a..b,dw x=w b-w a:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · simpa [uIcc_of_le hab] using hDiff
    · exact hdw.intervalIntegrable_of_Icc hab
  have hb(x)(hx:x∈Icc a b):|w x|≤1/lam:=by
    unfold w
    rw [abs_inv,←one_div]
    exact one_div_le_one_div_of_le hlam (hLower x hx)
  have haB:=hb a ⟨le_rfl,hab⟩
  have hbB:=hb b ⟨hab,le_rfl⟩
  change (∫x in a..b,|dw x|)≤_
  rcases hSign with h|h
  · have hNeg(x)(hx:x∈Icc a b):dw x≤0:=div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h x hx)) (sq_nonneg _)
    have hI:∫x in a..b,|dw x|=∫x in a..b,-dw x:=by
      apply intervalIntegral.integral_congr
      exact fun x hx=>abs_of_nonpos (hNeg x (by simpa [uIcc_of_le hab] using hx))
    rw [hI,intervalIntegral.integral_neg,hFTC]
    rw [show 2/lam=1/lam+1/lam by ring]
    linarith only [haB,hbB,le_abs_self (w a),neg_le_abs (w b)]
  · have hPos(x)(hx:x∈Icc a b):0≤dw x:=div_nonneg (neg_nonneg.mpr (h x hx)) (sq_nonneg _)
    have hI:∫x in a..b,|dw x|=∫x in a..b,dw x:=by
      apply intervalIntegral.integral_congr
      exact fun x hx=>abs_of_nonneg (hPos x (by simpa [uIcc_of_le hab] using hx))
    rw [hI,hFTC]
    rw [show 2/lam=1/lam+1/lam by ring]
    linarith only [haB,hbB,le_abs_self (w b),neg_le_abs (w a)]

/-- True first derivative oscillatory integral estimate from ordinary
interval integration by parts; no Fresnel/stationary model hypothesis.
The phase derivative and its derivative are literal functions supplied
with their actual derivative laws on the interval. -/
theorem actualOscillation_first {a b lam:ℝ}(hab:a≤b)(hlam:0<lam)
    (f u du:ℝ→ℝ)(hf:ContinuousOn f (Icc a b))(hu:ContinuousOn u (Icc a b))
    (hdu:ContinuousOn du (Icc a b))(hfD:∀x∈Icc a b,HasDerivAt f (u x) x)
    (huD:∀x∈Icc a b,HasDerivAt u (du x) x)(hLower:∀x∈Icc a b,lam≤|u x|)
    (hSign:(∀x∈Icc a b,0≤du x)∨(∀x∈Icc a b,du x≤0)):
    ‖∫x in a..b,actualPhaseExp f x‖≤4/lam:=by
  let w:ℝ→ℂ:=fun x=>(-Complex.I)*((u x)⁻¹:ℝ)
  let dw:ℝ→ℂ:=fun x=>(-Complex.I)*((-du x/(u x)^2:ℝ):ℂ)
  let V:=actualPhaseExp f
  let dV:ℝ→ℂ:=fun x=>(u x:ℂ)*Complex.I*V x
  have hNZ(x)(hx:x∈Icc a b):u x≠0:=by
    intro h;have H:=hLower x hx;rw [h,abs_zero] at H;linarith
  have hw:ContinuousOn w (Icc a b):=continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (hu.inv₀ hNZ))
  have hdw:ContinuousOn dw (Icc a b):=continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (hdu.neg.div (hu.pow 2) (fun x hx=>pow_ne_zero _ (hNZ x hx))))
  have hV:ContinuousOn V (Icc a b):=actualPhaseExp_continuousOn hf
  have hdV:ContinuousOn dV (Icc a b):=((Complex.continuous_ofReal.comp_continuousOn hu).mul continuousOn_const).mul hV
  have hDw(x)(hx:x∈Icc a b):HasDerivAt w (dw x) x:=
    ((huD x hx).inv (hNZ x hx)).ofReal_comp.const_mul _
  have hDV(x)(hx:x∈Icc a b):HasDerivAt V (dV x) x:=actualPhaseExp_hasDeriv (hfD x hx)
  have hIBP:∫ x in a..b,w x*dV x=w b*V b-w a*V a-∫x in a..b,dw x*V x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hab] using hw
    · simpa [uIcc_of_le hab] using hV
    · rw [min_eq_left hab,max_eq_right hab]
      exact fun x hx=>hDw x (Ioo_subset_Icc_self hx)
    · rw [min_eq_left hab,max_eq_right hab]
      exact fun x hx=>hDV x (Ioo_subset_Icc_self hx)
    · exact hdw.intervalIntegrable_of_Icc hab
    · exact hdV.intervalIntegrable_of_Icc hab
  have hWV:∫x in a..b,w x*dV x=∫x in a..b,V x:=by
    apply intervalIntegral.integral_congr
    intro x hx
    have hX:x∈Icc a b:=by simpa [uIcc_of_le hab] using hx
    have hU:u x≠0:=hNZ x hX
    unfold w dV
    push_cast
    have hUC:(u x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hU
    calc
      _=((u x:ℂ)⁻¹*(u x:ℂ))*(-(Complex.I*Complex.I))*V x:=by ring
      _=V x:=by rw [inv_mul_cancel₀ hUC,Complex.I_mul_I,neg_neg,one_mul,one_mul]
  have hW(x)(hx:x∈Icc a b):‖w x*V x‖≤1/lam:=by
    unfold w
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_inv,←one_div,
      actualPhaseExp_norm,mul_one]
    exact one_div_le_one_div_of_le hlam (hLower x hx)
  have hDwv:‖∫x in a..b,dw x*V x‖≤2/lam:=by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have hEq:(∫x in a..b,‖dw x*V x‖)=∫x in a..b,|-du x/(u x)^2|:=by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖(-Complex.I)*((-du x/(u x)^2:ℝ):ℂ)*V x‖=|-du x/(u x)^2|
      rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,actualPhaseExp_norm,mul_one]
    rw [hEq]
    exact actualReciprocal_variation hab hlam u du hu hdu huD hLower hSign
  rw [←hWV,hIBP]
  calc
    _≤‖w b*V b-w a*V a‖+‖∫x in a..b,dw x*V x‖:=norm_sub_le _ _
    _≤(‖w b*V b‖+‖w a*V a‖)+2/lam:=add_le_add (norm_sub_le _ _) hDwv
    _≤4/lam:=by
      rw [show 4/lam=1/lam+1/lam+2/lam by ring]
      exact add_le_add (add_le_add (hW b ⟨hab,le_rfl⟩) (hW a ⟨le_rfl,hab⟩)) le_rfl

end
end R532
