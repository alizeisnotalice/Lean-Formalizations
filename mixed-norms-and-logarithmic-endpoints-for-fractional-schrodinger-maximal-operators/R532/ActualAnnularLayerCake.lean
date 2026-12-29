module
public import R532.ActualAnnularSharpEndpoints
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

theorem layercake_power_actual {α:Type*}[MeasurableSpace α](μ:Measure α)
    {g:α→ℂ}(hg:Measurable g){p:ℝ}(hp:0<p):
    (∫⁻x,‖g x‖ₑ^p∂μ)=∫⁻t in Ioi (0:ℝ),μ {x|t<‖g x‖}*ENNReal.ofReal (p*t^(p-1)):=by
  have hi:∀t>0,IntervalIntegrable (fun t:ℝ=>p*t^(p-1)) volume 0 t:=fun t ht=>
    (intervalIntegral.intervalIntegrable_rpow' (by linarith: -1<p-1)).const_mul _
  have hn:∀ᵐt∂volume.restrict (Ioi (0:ℝ)),0≤p*t^(p-1):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  have H:=lintegral_comp_eq_lintegral_meas_lt_mul μ (ae_of_all _ fun x=>norm_nonneg (g x)) hg.norm.aemeasurable hi hn
  rw[←H]
  apply lintegral_congr
  intro x
  have he:(∫ t in (0:ℝ)..‖g x‖,p*t^(p-1))=‖g x‖^p:=by
    rw[intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),
      show p-1+1=p by ring,Real.zero_rpow hp.ne',sub_zero,mul_div_cancel₀ _ hp.ne']
  rw[he,←ofReal_norm];exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g x)) hp.le

theorem positive_power_interval (s c:ℝ)(hs:0<s)(hc:0≤c):
    (∫⁻t in Ioo (0:ℝ) c,ENNReal.ofReal (t^(s-1)))=ENNReal.ofReal (c^s/s):=by
  have hi:IntervalIntegrable (fun t:ℝ=>t^(s-1)) volume 0 c:=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hI:IntegrableOn (fun t:ℝ=>t^(s-1)) (Ioc 0 c):=hi.1
  have hI':IntegrableOn (fun t:ℝ=>t^(s-1)) (Ioo 0 c):=hI.mono_set Ioo_subset_Ioc_self
  have hn:∀ᵐt∂volume.restrict (Ioo (0:ℝ) c),0≤t^(s-1):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw[←ofReal_integral_eq_lintegral_ofReal hI' hn]
  rw[←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hc,
    integral_rpow (Or.inl (by linarith)),show s-1+1=s by ring,Real.zero_rpow hs.ne',sub_zero]

theorem negative_power_tail (s c:ℝ)(hs:0<s)(hc:0<c):
    (∫⁻t in Ici c,ENNReal.ofReal (t^(-s-1)))=ENNReal.ofReal (c^(-s)/s):=by
  have hi:IntegrableOn (fun t:ℝ=>t^(-s-1)) (Ioi c):=integrableOn_Ioi_rpow_of_lt (by linarith) hc
  have hI:IntegrableOn (fun t:ℝ=>t^(-s-1)) (Ici c):=by
    rwa[integrableOn_Ici_iff_integrableOn_Ioi]
  have hn:∀ᵐ t∂volume.restrict (Ici c),0≤t^(-s-1):=by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact Real.rpow_nonneg (hc.le.trans ht) _
  rw[←ofReal_integral_eq_lintegral_ofReal hI hn,integral_Ici_eq_integral_Ioi,
    integral_Ioi_rpow_of_lt (by linarith) hc]
  congr 1
  rw[show -s-1+1=-s by ring]
  ring

end
end R532.CFJLZSelection
