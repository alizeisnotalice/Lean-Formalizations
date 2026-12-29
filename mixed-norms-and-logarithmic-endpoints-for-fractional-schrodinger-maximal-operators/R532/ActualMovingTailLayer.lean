module
public import R532.ActualMovingAmplitude
public import R532.ActualMovingWeak
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMoving_high_layer {p r ell:ℝ}(hr:0<r)(hp:r<p)(hell:0<ell)
    (f:ℝ→ℂ)(hf:Measurable f):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(ell*(p-r)-1))*highPower volume f r (t^ell))=
      ENNReal.ofReal (1/(ell*(p-r)))*(∫⁻x,‖f x‖ₑ^p):=by
  let b:=ell*(p-r)
  have hb:0<b:=mul_pos hell (sub_pos.mpr hp)
  have hm:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (z.1^(b-1))*(if z.1^ell<‖f z.2‖ then ‖f z.2‖ₑ^r else 0)):=
    ((measurable_id.pow_const _).ennreal_ofReal.comp measurable_fst).mul
      (Measurable.ite (measurableSet_lt (measurable_fst.pow_const ell) (hf.norm.comp measurable_snd))
        ((hf.eNorm.pow_const r).comp measurable_snd) measurable_const)
  have hpoint(t:ℝ):ENNReal.ofReal (t^(b-1))*highPower volume f r (t^ell)=
      ∫⁻x,ENNReal.ofReal (t^(b-1))*(if t^ell<‖f x‖ then ‖f x‖ₑ^r else 0):=by
    symm
    exact lintegral_const_mul _ (Measurable.ite (measurableSet_lt measurable_const hf.norm)
      (hf.eNorm.pow_const r) measurable_const)
  change (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(b-1))*highPower volume f r (t^ell))=ENNReal.ofReal (1/b)*_
  simp_rw [hpoint]
  rw [lintegral_lintegral_swap hm.aemeasurable,←lintegral_const_mul _ (hf.eNorm.pow_const p)]
  apply lintegral_congr
  intro x
  let a:=‖f x‖
  let u:=a^(1/ell)
  have ha:0≤a:=norm_nonneg _
  have hu:0≤u:=Real.rpow_nonneg ha _
  have hU:u^ell=a:=by unfold u;rw [←Real.rpow_mul ha,show (1/ell)*ell=1 by field_simp [hell.ne'],Real.rpow_one]
  have he:∀ᵐt∂volume.restrict (Ioi (0:ℝ)),
      ENNReal.ofReal (t^(b-1))*(if t^ell<‖f x‖ then ‖f x‖ₑ^r else 0)=
      (Iio u).indicator (fun t=>ENNReal.ofReal (t^(b-1))*‖f x‖ₑ^r) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hx:t^ell<a↔t<u:=by rw [←hU];exact Real.rpow_lt_rpow_iff ht.le hu hell
    change ENNReal.ofReal (t^(b-1))*(if t^ell<a then ‖f x‖ₑ^r else 0)=_
    by_cases h:t<u <;> simp [h,hx]
  rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio u∩Ioi 0=Ioo 0 u by ext t;simp [and_comm]]
  rw [lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(b-1))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw [positive_power_interval b u hb hu]
  have hP:u^b=a^(p-r):=by unfold u b;rw [←Real.rpow_mul ha,show (1/ell)*(ell*(p-r))=p-r by field_simp [hell.ne']]
  rw [hP,div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg ha _),←ENNReal.ofReal_rpow_of_nonneg ha (by linarith)]
  change (ENNReal.ofReal a)^(p-r)*ENNReal.ofReal b⁻¹*‖f x‖ₑ^r=_
  rw [show ENNReal.ofReal a=‖f x‖ₑ from ofReal_norm (f x)]
  calc
    _=ENNReal.ofReal b⁻¹*(‖f x‖ₑ^(p-r)*‖f x‖ₑ^r):=by simp only [mul_assoc,mul_left_comm,mul_comm]
    _=_:=by rw [←ENNReal.rpow_add_of_nonneg _ _ (by linarith) hr.le,show p-r+r=p by ring,one_div]

theorem actualMoving_low_layer {p r ell:ℝ}(hp:0<p)(hr:p<r)(hell:0<ell)
    (f:ℝ→ℂ)(hf:Measurable f):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(-ell*(r-p)-1))*lowPower volume f r (2*t^ell))=
      ENNReal.ofReal ((2:ℝ)^(r-p)/(ell*(r-p)))*(∫⁻x,‖f x‖ₑ^p):=by
  let b:=ell*(r-p)
  have hb:0<b:=mul_pos hell (sub_pos.mpr hr)
  have hm:Measurable (fun z:ℝ×ℝ=>ENNReal.ofReal (z.1^(-b-1))*(if ‖f z.2‖≤2*z.1^ell then ‖f z.2‖ₑ^r else 0)):=
    ((measurable_id.pow_const _).ennreal_ofReal.comp measurable_fst).mul
      (Measurable.ite (measurableSet_le (hf.norm.comp measurable_snd) (measurable_const.mul (measurable_fst.pow_const ell)))
        ((hf.eNorm.pow_const r).comp measurable_snd) measurable_const)
  have hpoint(t:ℝ):ENNReal.ofReal (t^(-b-1))*lowPower volume f r (2*t^ell)=
      ∫⁻x,ENNReal.ofReal (t^(-b-1))*(if ‖f x‖≤2*t^ell then ‖f x‖ₑ^r else 0):=by
    symm
    exact lintegral_const_mul _ (Measurable.ite (measurableSet_le hf.norm measurable_const)
      (hf.eNorm.pow_const r) measurable_const)
  rw [show -ell*(r-p)-1= -(ell*(r-p))-1 by ring]
  change (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(-b-1))*lowPower volume f r (2*t^ell))=ENNReal.ofReal ((2:ℝ)^(r-p)/b)*_
  simp_rw [hpoint]
  rw [lintegral_lintegral_swap hm.aemeasurable,←lintegral_const_mul _ (hf.eNorm.pow_const p)]
  apply lintegral_congr
  intro x
  by_cases hz:f x=0
  · simp [hz,ENNReal.zero_rpow_of_pos (show 0<r by linarith),ENNReal.zero_rpow_of_pos hp]
  let a:=‖f x‖
  let u:=(a/2)^(1/ell)
  have ha:0<a:=norm_pos_iff.mpr hz
  have hu:0<u:=by unfold u;positivity
  have hU:u^ell=a/2:=by unfold u;rw [←Real.rpow_mul (by positivity),show (1/ell)*ell=1 by field_simp [hell.ne'],Real.rpow_one]
  have he:∀ᵐt∂volume.restrict (Ioi (0:ℝ)),
      ENNReal.ofReal (t^(-b-1))*(if ‖f x‖≤2*t^ell then ‖f x‖ₑ^r else 0)=
      (Ici u).indicator (fun t=>ENNReal.ofReal (t^(-b-1))*‖f x‖ₑ^r) t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hx:a≤2*t^ell↔u≤t:=by
      rw [←div_le_iff₀' (by norm_num:0<(2:ℝ)),←hU]
      exact Real.rpow_le_rpow_iff hu.le ht.le hell
    change ENNReal.ofReal (t^(-b-1))*(if a≤2*t^ell then ‖f x‖ₑ^r else 0)=_
    by_cases h:u≤t <;> simp [h,hx]
  rw [lintegral_congr_ae he,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (show Ici u⊆Ioi 0 from fun t ht=>hu.trans_le ht)]
  rw [lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(-b-1))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw [negative_power_tail b u hb hu]
  have hP:u^(-b)=a^(p-r)*2^(r-p):=by
    unfold u b
    rw [←Real.rpow_mul (by positivity),show (1/ell)*(-(ell*(r-p)))=p-r by field_simp [hell.ne'] <;> ring,
      Real.div_rpow ha.le (by norm_num:0≤(2:ℝ)),show p-r= -(r-p) by ring,Real.rpow_neg (by norm_num:0≤(2:ℝ)),div_inv_eq_mul,show -(r-p)=p-r by ring]
  rw [hP,div_eq_mul_inv,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_pos ha,ofReal_norm]
  have hPow:(‖f x‖ₑ)^(p-r)*(‖f x‖ₑ)^r=‖f x‖ₑ^p:=by rw [←ENNReal.rpow_add _ _ (by simpa using hz) (by simp),show p-r+r=p by ring]
  calc
    _=ENNReal.ofReal ((2:ℝ)^(r-p))*ENNReal.ofReal b⁻¹*(‖f x‖ₑ^(p-r)*‖f x‖ₑ^r):=by simp only [mul_assoc,mul_left_comm,mul_comm]
    _=_:=by rw [hPow,←ENNReal.ofReal_mul (by positivity),div_eq_mul_inv]

end
end R532
