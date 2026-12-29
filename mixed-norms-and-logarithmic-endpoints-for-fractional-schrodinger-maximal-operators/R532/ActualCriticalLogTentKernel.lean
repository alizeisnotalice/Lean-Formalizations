module
public import R532.ActualCriticalLogRepresentation
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology ContDiff FourierTransform Interval
noncomputable section
set_option maxHeartbeats 3000000

def actualCriticalLogTentKernel (a z:ℝ):ℂ:=𝓕⁻ (fun ξ:ℝ=>(actualCriticalLogTent a ξ:ℂ)) z

theorem actualCriticalLogTent_measurable {a:ℝ}(ha:0<a):
    Continuous (actualCriticalLogTent a):=continuous_const.max (continuous_const.sub (continuous_abs.div_const _))

theorem actualCriticalLogTent_integrable {a:ℝ}(ha:0<a):
    Integrable (fun ξ:ℝ=>(actualCriticalLogTent a ξ:ℂ)):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-a) a) ?_).mp
    ((Complex.continuous_ofReal.comp (actualCriticalLogTent_measurable ha)).continuousOn.integrableOn_compact isCompact_Icc)
  intro ξ hξ
  by_contra h
  have H : a < |ξ| :=lt_of_not_ge (fun H=>h (abs_le.mp H))
  exact hξ (by change ((max 0 (1-|ξ|/a):ℝ):ℂ)=0;rw [max_eq_left (sub_nonpos.mpr ((one_le_div ha).mpr H.le)),Complex.ofReal_zero])

theorem actualCriticalLogTentKernel_scaling {a:ℝ}(ha:0<a)(z:ℝ):
    actualCriticalLogTentKernel a z=(a:ℂ)*actualCriticalLogTentKernel 1 (a*z):=by
  unfold actualCriticalLogTentKernel
  have he:(fun ξ:ℝ=>(actualCriticalLogTent a ξ:ℂ))=diagonalDyadicSymbol (fun ξ=>((actualCriticalLogTent 1 ξ):ℂ)) 0 ∘ (fun ξ=>ξ/a):=by
    funext ξ
    simp only [Function.comp_apply,diagonalDyadicSymbol,pow_zero,div_one]
    unfold actualCriticalLogTent
    rw [abs_div,abs_of_pos ha,div_one]
  have he':(fun ξ:ℝ=>(actualCriticalLogTent a ξ:ℂ))=(fun ξ:ℝ=>(actualCriticalLogTent 1 (ξ/a):ℂ)):=by
    funext ξ;unfold actualCriticalLogTent;rw [abs_div,abs_of_pos ha,div_one]
  rw [he']
  exact lineInv_dilate (fun ξ:ℝ=>(actualCriticalLogTent 1 ξ:ℂ)) ha z

theorem actualCriticalLogTentKernel_bound (z:ℝ):
    ‖actualCriticalLogTentKernel 1 z‖≤2:=by
  unfold actualCriticalLogTentKernel
  rw [lineFourierInv_function]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hEq:(fun ξ:ℝ=>‖linePhase ξ z*(actualCriticalLogTent 1 ξ:ℂ)‖)=actualCriticalLogTent 1:=by
    funext ξ;rw [norm_mul,linePhase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg (actualCriticalLogTent_nonneg _ _)]
  rw [hEq]
  have hI:Integrable (actualCriticalLogTent 1):=by
    have H:Integrable (fun ξ:ℝ=>(actualCriticalLogTent 1 ξ:ℂ)):=actualCriticalLogTent_integrable zero_lt_one
    exact (H.norm).congr (ae_of_all _ fun x=>Complex.norm_real _ |>.trans (Real.norm_of_nonneg (actualCriticalLogTent_nonneg _ _)))
  have he:(actualCriticalLogTent 1)=(Icc (-1:ℝ) 1).indicator (actualCriticalLogTent 1):=by
    funext x;by_cases h:x∈Icc (-1:ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,actualCriticalLogTent,max_eq_left]
      have H : 1 < |x| :=lt_of_not_ge (fun H=>h (abs_le.mp H))
      linarith
  rw [he,integral_indicator measurableSet_Icc]
  refine (setIntegral_mono_on hI.integrableOn (integrable_const 1) measurableSet_Icc
    (fun x _=>actualCriticalLogTent_le_one zero_lt_one x)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc]
  norm_num

theorem actualCriticalLogTentKernel_osc {z:ℝ}(hz:z≠0):
    ‖actualCriticalLogTentKernel 1 z‖≤4/(2*Real.pi*z)^2:=by
  let c:ℂ:=((2*Real.pi*z:ℝ):ℂ)*Complex.I
  have hc:c≠0:=mul_ne_zero (by exact_mod_cast mul_ne_zero Real.two_pi_pos.ne' hz) Complex.I_ne_zero
  let E:ℝ→ℂ:=fun ξ=>Complex.exp (c*(ξ:ℂ))
  have hE(ξ:ℝ):HasDerivAt E (c*E ξ) ξ:=by
    have H:=(((hasDerivAt_id ξ).ofReal_comp).const_mul c).cexp
    simpa [E,mul_comm] using H
  let P:ℝ→ℂ:=fun ξ=>(1-(ξ:ℂ))*E ξ/c+E ξ/c^2
  let Q:ℝ→ℂ:=fun ξ=>(1+(ξ:ℂ))*E ξ/c-E ξ/c^2
  have hP(ξ:ℝ):HasDerivAt P ((1-(ξ:ℂ))*E ξ) ξ:=by
    have H:=((((hasDerivAt_id ξ).ofReal_comp.const_sub (1:ℂ)).mul (hE ξ)).div_const c).add ((hE ξ).div_const (c^2))
    convert H using 1
    · funext x; rfl
    · simp only [id_eq,Complex.ofReal_one]; field_simp [hc] <;> ring
  have hQ(ξ:ℝ):HasDerivAt Q ((1+(ξ:ℂ))*E ξ) ξ:=by
    have H:=((((hasDerivAt_id ξ).ofReal_comp.const_add (1:ℂ)).mul (hE ξ)).div_const c).sub ((hE ξ).div_const (c^2))
    convert H using 1
    · funext x; rfl
    · simp only [id_eq,Complex.ofReal_one]; field_simp [hc] <;> ring
  have hEq(ξ:ℝ):linePhase ξ z=E ξ:=by unfold linePhase E c;congr 1;push_cast;ring
  have hT(ξ:ℝ):actualCriticalLogTent 1 ξ=(if ξ∈Icc (-1:ℝ) 1 then 1-|ξ| else 0):=by
    unfold actualCriticalLogTent
    rw [div_one]
    by_cases h:ξ∈Icc (-1:ℝ) 1
    · rw [if_pos h,max_eq_right (sub_nonneg.mpr (abs_le.mpr h))]
    · rw [if_neg h,max_eq_left (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (fun H=>h (abs_le.mp H)))))]
  have hInv:actualCriticalLogTentKernel 1 z=(∫ξ in (-1:ℝ)..0,(1+(ξ:ℂ))*E ξ)+(∫ξ in (0:ℝ)..1,(1-(ξ:ℂ))*E ξ):=by
    unfold actualCriticalLogTentKernel
    rw [lineFourierInv_function]
    have he:(fun ξ:ℝ=>linePhase ξ z*(actualCriticalLogTent 1 ξ:ℂ))=
        (Icc (-1:ℝ) 1).indicator (fun ξ=>E ξ*((1-|ξ|:ℝ):ℂ)):=by
      funext ξ
      rw [hEq,hT]
      by_cases h:ξ∈Icc (-1:ℝ) 1 <;> simp [h]
    rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:-1≤(1:ℝ))]
    have hCont:Continuous (fun ξ:ℝ=>E ξ*((1-|ξ|:ℝ):ℂ)):=by unfold E;fun_prop
    rw [←intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable (-1) 0) (hCont.intervalIntegrable 0 1)]
    congr 1
    · apply intervalIntegral.integral_congr
      intro ξ hξ
      rw [uIcc_of_le (by norm_num:-1≤(0:ℝ))] at hξ
      change E ξ*((1-|ξ|:ℝ):ℂ)=(1+(ξ:ℂ))*E ξ
      rw [abs_of_nonpos hξ.2,sub_neg_eq_add,Complex.ofReal_add,Complex.ofReal_one]
      ring
    · apply intervalIntegral.integral_congr
      intro ξ hξ
      rw [uIcc_of_le (by norm_num:0≤(1:ℝ))] at hξ
      change E ξ*((1-|ξ|:ℝ):ℂ)=(1-(ξ:ℂ))*E ξ
      rw [abs_of_nonneg hξ.1,Complex.ofReal_sub,Complex.ofReal_one]
      ring
  rw [hInv,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _=>hQ ξ),intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _=>hP ξ)]
  · have h0:E 0=1:=by unfold E;simp
    have he:(Q 0-Q (-1)+(P 1-P 0))=(E 1+E (-1)-2)/c^2:=by
      unfold P Q
      rw [h0]
      norm_num
      field_simp [hc] <;> ring
    rw [he,norm_div,norm_pow]
    have hE₁(ξ:ℝ):‖E ξ‖=1:=by rw [←hEq,linePhase_norm]
    have hB:‖E 1+E (-1)-2‖≤4:=(norm_sub_le _ _).trans (by
      have H:=norm_add_le (E 1) (E (-1));simp_rw [hE₁] at H;norm_num;linarith)
    have hC:‖c‖=|2*Real.pi*z|:=by unfold c;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    rw [hC,sq_abs]
    exact div_le_div_of_nonneg_right hB (sq_nonneg _)
  · exact (continuous_const.sub Complex.continuous_ofReal |>.mul (by unfold E;fun_prop)).intervalIntegrable _ _
  · exact (continuous_const.add Complex.continuous_ofReal |>.mul (by unfold E;fun_prop)).intervalIntegrable _ _

end
end R532
