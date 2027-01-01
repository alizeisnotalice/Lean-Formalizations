module
public import R604.ActualHilbertRealMaximal
public import R604.CZBadBudget

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter
open scoped ENNReal
noncomputable section

theorem conjugateKernel_bounded {a:ℝ} (ha:0<a) (t:ℝ):‖conjugateKernel a t‖≤1/a:=by
  unfold conjugateKernel
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0≤Real.pi*(a^2+t^2) by positivity)]
  apply (div_le_div_iff₀ (by positivity) ha).mpr
  have h1: a*|t|≤a^2+t^2:=by
    nlinarith [sq_nonneg (a-|t|),sq_nonneg a,sq_abs t]
  have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
  calc _≤a^2+t^2:=by nlinarith
       _=1*(a^2+t^2):=by ring
       _≤Real.pi*(a^2+t^2):=mul_le_mul_of_nonneg_right hp (by positivity)
       _=_:=by ring

theorem conjugateKernel_continuous {a:ℝ} (ha:0<a):Continuous (conjugateKernel a):=by
  unfold conjugateKernel
  exact Complex.continuous_ofReal.comp (continuous_id.div (by fun_prop) (fun t=>by positivity))

theorem conjugateKernel_integrand {a:ℝ} (ha:0<a) {f:ℝ→ℂ} (hf:Integrable f) (x:ℝ):
    Integrable (fun y=>conjugateKernel a (x-y)*f y):=by
  apply (hf.norm.const_mul (1/a)).mono'
    (((conjugateKernel_continuous ha).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with y
  change ‖conjugateKernel a (x-y)*f y‖≤(1/a)*‖f y‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (conjugateKernel_bounded ha _) (norm_nonneg _)

theorem conjugateKernel_diff_bound {a u v w:ℝ} (ha:0<a) (hw:0<w)
    (hnear:|u-v|≤w) (hfar:2*w≤|v|) :
    ‖conjugateKernel a u-conjugateKernel a v‖≤10*radialEnvelope w v:=by
  have hv:0 < |v|:=lt_of_lt_of_le (by positivity) hfar
  have hu:|v|/2≤|u|:=by
    have H:=abs_sub_abs_le_abs_sub v u
    rw [abs_sub_comm v u] at H
    linarith
  have hU:0 < |u|:=lt_of_lt_of_le (by positivity) hu
  have hd:0<a^2+u^2:=by positivity
  have he:0<a^2+v^2:=by positivity
  have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
  unfold conjugateKernel
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hAlg:u/(Real.pi*(a^2+u^2))-v/(Real.pi*(a^2+v^2))=
      ((u-v)*(a^2-u*v))/(Real.pi*((a^2+u^2)*(a^2+v^2))):=by
    field_simp [Real.pi_ne_zero,hd.ne',he.ne'];ring
  rw [hAlg,abs_div,abs_mul,abs_of_nonneg (by positivity:0≤Real.pi*((a^2+u^2)*(a^2+v^2)))]
  have hT:|a^2-u*v|≤(a^2+u^2)+(a^2+v^2):=by
    have H:=abs_sub (a^2) (u*v)
    rw [abs_of_nonneg (sq_nonneg a),abs_mul] at H
    nlinarith [sq_nonneg (|u|-|v|),sq_abs u,sq_abs v,sq_nonneg a]
  have hUV: |u-v| *|a^2-u*v|/(Real.pi*((a^2+u^2)*(a^2+v^2))) ≤
      w*((a^2+u^2)+(a^2+v^2))/((a^2+u^2)*(a^2+v^2)):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hN:|u-v| *|a^2-u*v|≤w*((a^2+u^2)+(a^2+v^2)) :=
      mul_le_mul hnear hT (abs_nonneg _) hw.le
    have hN':w*((a^2+u^2)+(a^2+v^2))≤
        (w*((a^2+u^2)+(a^2+v^2)))*Real.pi:=by
      simpa using mul_le_mul_of_nonneg_left hp (by positivity:0≤w*((a^2+u^2)+(a^2+v^2)))
    have H:=mul_le_mul_of_nonneg_right (hN.trans hN') (show 0≤(a^2+u^2)*(a^2+v^2) by positivity)
    convert H using 1 <;> ring
  apply hUV.trans
  have hF:w*((a^2+u^2)+(a^2+v^2))/((a^2+u^2)*(a^2+v^2))=
      w*(1/(a^2+u^2)+1/(a^2+v^2)):=by field_simp [hd.ne',he.ne'];ring
  rw [hF]
  have hv2:0<v^2:=by rw [←sq_abs]; positivity
  have hu2:v^2≤4*(a^2+u^2):=by
    have H:=pow_le_pow_left₀ (show 0≤|v|/2 by positivity) hu 2
    rw [div_pow,sq_abs,sq_abs] at H
    nlinarith [sq_nonneg a]
  have hI:1/(a^2+u^2)≤4/(v^2):=(div_le_div_iff₀ hd hv2).mpr (by linarith)
  have hJ:1/(a^2+v^2)≤1/(v^2):=(div_le_div_iff₀ he hv2).mpr (by nlinarith [sq_nonneg a])
  apply (mul_le_mul_of_nonneg_left (add_le_add hI hJ) hw.le).trans
  unfold radialEnvelope
  have hW:w^2≤v^2:=by
    have H:=pow_le_pow_left₀ hw.le (show w≤|v| by linarith) 2
    simpa only [sq_abs] using H
  have heq:w*(4/v^2+1/v^2)=5*w/v^2:=by ring
  rw [heq,show (10:ℝ)*(w/(w^2+v^2))=10*w/(w^2+v^2) by ring]
  apply (div_le_div_iff₀ hv2 (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hW hw.le]

theorem radialEnvelope_integral_uniform {w:ℝ} (hw:0<w) (c:ℝ):
    (∫⁻x,ENNReal.ofReal (radialEnvelope w (x-c)))≤16:=by
  have H:=radialEnvelope_integral_le hw c (fun _=>1) measurable_const
  have hM:realCenteredHL (fun _=>1) c=1:=by
    rw [realCenteredHL_allRadii _ measurable_const]
    apply le_antisymm
    · refine iSup_le fun r=>iSup_le fun hr=>?_
      unfold realBallAvg
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_ball,one_mul,ENNReal.div_self (ENNReal.ofReal_pos.mpr (by positivity:0<2*r)).ne' ENNReal.ofReal_ne_top]
    · have H':realBallAvg (fun _=>1) c 1=1:=by
        unfold realBallAvg
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_ball,one_mul,ENNReal.div_self (ENNReal.ofReal_pos.mpr (by norm_num:0<2*(1:ℝ))).ne' ENNReal.ofReal_ne_top]
      exact H'.symm.le.trans (le_iSup_of_le 1 (le_iSup_of_le zero_lt_one le_rfl))
  rw [hM,mul_one] at H
  refine le_trans ?_ H
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (radialEnvelope w (x-c))≤ENNReal.ofReal (radialEnvelope w (c-x))*1
  rw [mul_one]
  unfold radialEnvelope
  rw [show (x-c)^2=(c-x)^2 by ring]

end
end R604
