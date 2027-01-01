module
public import R604.ActualInterpolationSplit
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_real_layercake_rpow {X:Type*}[MeasurableSpace X](μ:Measure X)
    {f:X→ℝ}(hf:AEMeasurable f μ)(hn:∀x,0≤f x){p:ℝ}(hp:0<p):
    (∫⁻x,ENNReal.ofReal (f x^p)∂μ)=
      ∫⁻t in Ioi 0,μ {x|t<f x}*ENNReal.ofReal (p*t^(p-1)):=by
  have hI:∀t>0,IntervalIntegrable (fun t:ℝ=>p*t^(p-1)) volume 0 t:=by
    intro t ht
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<p-1)).const_mul p
  have hN:∀ᵐt:ℝ∂volume.restrict (Ioi 0),0≤p*t^(p-1):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hp.le (Real.rpow_nonneg (le_of_lt ht) _)
  have H:=lintegral_comp_eq_lintegral_meas_lt_mul μ (Filter.Eventually.of_forall hn) hf hI hN
  have hEq:∀x: X,(∫t in 0..f x,p*t^(p-1))=f x^p:=by
    intro x
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith)),
      show p-1+1=p by ring,Real.zero_rpow hp.ne',sub_zero]
    field_simp
  simpa only [hEq] using H

theorem actual_ennreal_layercake_rpow_le {X:Type*}[MeasurableSpace X](μ:Measure X)
    {f:X→ℝ≥0∞}(hf:AEMeasurable f μ){p:ℝ}(hp:0<p)(Q:ℝ→ℝ≥0∞)
    (hQ:∀t:ℝ,0<t→μ {x|ENNReal.ofReal t<f x}≤Q t):
    (∫⁻x,(f x)^p∂μ)≤∫⁻t in Ioi 0,Q t*ENNReal.ofReal (p*t^(p-1)):=by
  let F:ℕ→X→ℝ≥0∞:=fun m x=>min (f x) (m:ℝ≥0∞)
  have hF:∀m:ℕ,AEMeasurable (F m) μ:=fun m=>hf.min aemeasurable_const
  have hM:Monotone (fun m:ℕ=>fun x=>(F m x)^p):=by
    intro m l hml x
    exact ENNReal.rpow_le_rpow (min_le_min_left _ (by exact_mod_cast hml)) hp.le
  have hP:∀x:X,(f x)^p=⨆m:ℕ,(F m x)^p:=by
    intro x
    rw [←ENNReal.iSup_rpow_of_pos hp]
    congr 1
    change f x=⨆m:ℕ,min (f x) (m:ℝ≥0∞)
    rw [←inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]
  simp_rw [hP]
  rw [lintegral_iSup' (fun m=>(hF m).pow_const p) (Filter.Eventually.of_forall (fun x m l h=>hM h x))]
  refine iSup_le fun m=>?_
  let G:X→ℝ:=fun x=>(F m x).toReal
  have hG:AEMeasurable G μ:=(hF m).ennreal_toReal
  have hN:∀x: X,0≤G x:=fun _=>ENNReal.toReal_nonneg
  have hTop:∀x:X,F m x≠⊤:=fun x=>ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)
  have hEq:∀x:X,(F m x)^p=ENNReal.ofReal (G x^p):=by
    intro x
    rw [←ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le,ENNReal.ofReal_toReal (hTop x)]
  simp_rw [hEq]
  rw [actual_real_layercake_rpow μ hG hN hp]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  apply mul_le_mul' ?_ le_rfl
  apply le_trans (measure_mono ?_) (hQ t ht)
  intro x hx
  change t<G x at hx
  change ENNReal.ofReal t<f x
  have H:ENNReal.ofReal t<ENNReal.ofReal (G x):=(ENNReal.ofReal_lt_ofReal_iff (ht.trans hx)).mpr hx
  rw [show ENNReal.ofReal (G x)=F m x from ENNReal.ofReal_toReal (hTop x)] at H
  exact H.trans_le (min_le_left _ _)
end
end R604
