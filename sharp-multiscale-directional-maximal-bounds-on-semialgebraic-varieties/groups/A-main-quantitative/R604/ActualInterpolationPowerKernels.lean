module
public import R604.ActualInterpolationLayercake
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_rpow_zero_to {q r:ℝ}(hq:-1<q)(hr:0≤r):
    (∫⁻t in Ioo 0 r,ENNReal.ofReal (t^q))=ENNReal.ofReal (r^(q+1)/(q+1)):=by
  have hI:IntegrableOn (fun t:ℝ=>t^q) (Ioo 0 r):=
    (intervalIntegral.intervalIntegrable_rpow' hq (a:=0) (b:=r)).1.mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hI]
  · rw [←integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hr,
      integral_rpow (Or.inl hq),Real.zero_rpow (by linarith:q+1≠0),sub_zero]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _

theorem actual_rpow_tail {q r:ℝ}(hq:q< -1)(hr:0<r):
    (∫⁻t in Ici r,ENNReal.ofReal (t^q))=ENNReal.ofReal (-r^(q+1)/(q+1)):=by
  have hI:IntegrableOn (fun t:ℝ=>t^q) (Ioi r):=integrableOn_Ioi_rpow_of_lt hq hr
  have hEq:(volume:Measure ℝ).restrict (Ici r)=volume.restrict (Ioi r):=by
    exact (restrict_Ioi_eq_restrict_Ici).symm
  rw [show (∫⁻t in Ici r,ENNReal.ofReal (t^q))=∫⁻t in Ioi r,ENNReal.ofReal (t^q) from by rw [hEq],
    ←ofReal_integral_eq_lintegral_ofReal hI]
  · rw [integral_Ioi_rpow_of_lt hq hr]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (hr.trans ht).le _

end
end R604
