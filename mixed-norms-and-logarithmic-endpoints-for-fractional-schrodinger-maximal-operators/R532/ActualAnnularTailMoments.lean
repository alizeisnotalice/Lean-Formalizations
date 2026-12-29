module
public import R532.ActualAnnularLayerCake

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

def highPower {α:Type*}[MeasurableSpace α](μ:Measure α)(f:α→ℂ)(q t:ℝ):ℝ≥0∞:=
  ∫⁻x,if t<‖f x‖ then ‖f x‖ₑ^q else 0∂μ

def lowPower {α:Type*}[MeasurableSpace α](μ:Measure α)(f:α→ℂ)(q t:ℝ):ℝ≥0∞:=
  ∫⁻x,if ‖f x‖≤t then ‖f x‖ₑ^q else 0∂μ

theorem highPower_measurable {α:Type*}[MeasurableSpace α](μ:Measure α)[SFinite μ]
    {f:α→ℂ}(hf:Measurable f)(q:ℝ):Measurable (highPower μ f q):=by
  exact Measurable.lintegral_prod_right' (ν:=μ) (Measurable.ite
    (measurableSet_lt measurable_fst (hf.norm.comp measurable_snd))
    ((hf.eNorm.pow_const q).comp measurable_snd) measurable_const)

theorem lowPower_measurable {α:Type*}[MeasurableSpace α](μ:Measure α)[SFinite μ]
    {f:α→ℂ}(hf:Measurable f)(q:ℝ):Measurable (lowPower μ f q):=by
  exact Measurable.lintegral_prod_right' (ν:=μ) (Measurable.ite
    (measurableSet_le (hf.norm.comp measurable_snd) measurable_fst)
    ((hf.eNorm.pow_const q).comp measurable_snd) measurable_const)

theorem highPower_layer {α:Type*}[MeasurableSpace α](μ:Measure α)[SFinite μ]
    {f:α→ℂ}(hf:Measurable f){p q:ℝ}(hq:0<q)(hpq:q<p):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-q-1))*highPower μ f q t)=
      ENNReal.ofReal (1/(p-q))*(∫⁻x,‖f x‖ₑ^p∂μ):=by
  have hm:Measurable (fun z:ℝ×α=>ENNReal.ofReal (z.1^(p-q-1))*(if z.1<‖f z.2‖ then ‖f z.2‖ₑ^q else 0)):=
    ((measurable_id.pow_const _).ennreal_ofReal.comp measurable_fst).mul
      (Measurable.ite (measurableSet_lt measurable_fst (hf.norm.comp measurable_snd))
        ((hf.eNorm.pow_const q).comp measurable_snd) measurable_const)
  have hpoint(t:ℝ):ENNReal.ofReal (t^(p-q-1))*highPower μ f q t=
      ∫⁻x,ENNReal.ofReal (t^(p-q-1))*(if t<‖f x‖ then ‖f x‖ₑ^q else 0)∂μ:=by
    symm
    exact lintegral_const_mul _ (Measurable.ite (measurableSet_lt measurable_const hf.norm)
      (hf.eNorm.pow_const q) measurable_const)
  simp_rw[hpoint]
  rw[lintegral_lintegral_swap hm.aemeasurable,←lintegral_const_mul _ (hf.eNorm.pow_const p)]
  apply lintegral_congr
  intro x
  have he:(fun t:ℝ=>ENNReal.ofReal (t^(p-q-1))*(if t<‖f x‖ then ‖f x‖ₑ^q else 0))=
      (Iio ‖f x‖).indicator (fun t=>ENNReal.ofReal (t^(p-q-1))*‖f x‖ₑ^q):=by
    funext t
    by_cases h:t<‖f x‖ <;> simp[h]
  rw[he,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio ‖f x‖∩Ioi 0=Ioo 0 ‖f x‖ by ext t;simp[and_comm]]
  rw[lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-q-1))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw[positive_power_interval (p-q) ‖f x‖ (by linarith) (norm_nonneg _)]
  rw[div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) (by linarith),ofReal_norm]
  calc
    _ = ENNReal.ofReal (p-q)⁻¹*(‖f x‖ₑ^(p-q)*‖f x‖ₑ^q):=by simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = _ :=by rw[←ENNReal.rpow_add_of_nonneg _ _ (by linarith) hq.le,show p-q+q=p by ring,one_div]

theorem lowPower_layer {α:Type*}[MeasurableSpace α](μ:Measure α)[SFinite μ]
    {f:α→ℂ}(hf:Measurable f){p q:ℝ}(hp:0<p)(hpq:p<q):
    (∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(p-q-1))*lowPower μ f q t)=
      ENNReal.ofReal (1/(q-p))*(∫⁻x,‖f x‖ₑ^p∂μ):=by
  have hm:Measurable (fun z:ℝ×α=>ENNReal.ofReal (z.1^(p-q-1))*(if ‖f z.2‖≤z.1 then ‖f z.2‖ₑ^q else 0)):=
    ((measurable_id.pow_const _).ennreal_ofReal.comp measurable_fst).mul
      (Measurable.ite (measurableSet_le (hf.norm.comp measurable_snd) measurable_fst)
        ((hf.eNorm.pow_const q).comp measurable_snd) measurable_const)
  have hpoint(t:ℝ):ENNReal.ofReal (t^(p-q-1))*lowPower μ f q t=
      ∫⁻x,ENNReal.ofReal (t^(p-q-1))*(if ‖f x‖≤t then ‖f x‖ₑ^q else 0)∂μ:=by
    symm
    exact lintegral_const_mul _ (Measurable.ite (measurableSet_le hf.norm measurable_const)
      (hf.eNorm.pow_const q) measurable_const)
  simp_rw[hpoint]
  rw[lintegral_lintegral_swap hm.aemeasurable,←lintegral_const_mul _ (hf.eNorm.pow_const p)]
  apply lintegral_congr
  intro x
  by_cases hx:f x=0
  · simp [hx,ENNReal.zero_rpow_of_pos (show 0<q by linarith),ENNReal.zero_rpow_of_pos hp]
  have hxn:0<‖f x‖:=norm_pos_iff.mpr hx
  have he:(fun t:ℝ=>ENNReal.ofReal (t^(p-q-1))*(if ‖f x‖≤t then ‖f x‖ₑ^q else 0))=
      (Ici ‖f x‖).indicator (fun t=>ENNReal.ofReal (t^(p-q-1))*‖f x‖ₑ^q):=by
    funext t
    by_cases h:‖f x‖≤t <;> simp[h]
  rw[he,lintegral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.mpr (show Ici ‖f x‖⊆Ioi 0 from fun t ht=>hxn.trans_le ht)]
  rw[lintegral_mul_const _ (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-q-1))) from (measurable_id.pow_const _).ennreal_ofReal)]
  rw[show p-q-1= -(q-p)-1 by ring,negative_power_tail (q-p) ‖f x‖ (by linarith) hxn]
  rw[div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_rpow_of_pos hxn,ofReal_norm]
  calc
    _ = ENNReal.ofReal (q-p)⁻¹*(‖f x‖ₑ^(-(q-p))*‖f x‖ₑ^q):=by simp only [mul_assoc,mul_left_comm,mul_comm]
    _ = _ :=by rw[←ENNReal.rpow_add _ _ (by simpa using hx) (by simp),show -(q-p)+q=p by ring,one_div]

end
end R532.CFJLZSelection
