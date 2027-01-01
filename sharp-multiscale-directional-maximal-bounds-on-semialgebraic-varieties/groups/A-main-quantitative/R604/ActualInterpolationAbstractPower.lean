module
public import R604.ActualInterpolationTonelli
public import R604.ActualInterpolationCoefficients
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1300000

theorem interpolationHigh_mass_measurable {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {f:X→ℂ}(hf:Measurable f)(L:ℝ):
    Measurable (fun t:ℝ=>∫⁻x,ENNReal.ofReal ‖interpolationHigh f (L*t) x‖∂μ):=by
  have H:Measurable (fun q:ℝ×X=>ENNReal.ofReal ‖interpolationHigh f (L*q.1) q.2‖):=by
    unfold interpolationHigh
    exact (Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd).norm)
      (hf.comp measurable_snd) measurable_const).norm.ennreal_ofReal
  exact H.lintegral_prod_right'

theorem interpolationLow_mass_measurable {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {f:X→ℂ}(hf:Measurable f)(L:ℝ):
    Measurable (fun t:ℝ=>∫⁻x,ENNReal.ofReal (‖interpolationLow f (L*t) x‖^2)∂μ):=by
  have H:Measurable (fun q:ℝ×X=>ENNReal.ofReal (‖interpolationLow f (L*q.1) q.2‖^2)):=by
    unfold interpolationLow
    exact (Measurable.ite (measurableSet_lt (measurable_const.mul measurable_fst) (hf.comp measurable_snd).norm)
      measurable_const (hf.comp measurable_snd)).norm.pow_const 2 |>.ennreal_ofReal
  exact H.lintegral_prod_right'

theorem actual_interp_distribution_power {X:Type*}[MeasurableSpace X](μ:Measure X)[SFinite μ]
    {f:X→ℂ}(hf:Measurable f){U:X→ℝ≥0∞}(hU:AEMeasurable U μ){A B p:ℝ}
    (hA:0<A)(hB:0<B)(hp:1<p)(hp2:p<2)
    (hDist:∀t:ℝ,0<t→
      μ {x|ENNReal.ofReal t<U x}≤
        ENNReal.ofReal (2*A)/ENNReal.ofReal t*(∫⁻x,ENNReal.ofReal ‖interpolationHigh f ((A/B^2)*t) x‖∂μ)+
        ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2*(∫⁻x,ENNReal.ofReal (‖interpolationLow f ((A/B^2)*t) x‖^2)∂μ)):
    (∫⁻x,(U x)^p∂μ)≤ENNReal.ofReal (actualInterpPowerConstant p*A^(2-p)*B^(2*p-2))*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p)∂μ):=by
  let L:=A/B^2
  have hL:0<L:=div_pos hA (sq_pos_of_pos hB)
  let H:=fun t:ℝ=>∫⁻x,ENNReal.ofReal ‖interpolationHigh f (L*t) x‖∂μ
  let J:=fun t:ℝ=>∫⁻x,ENNReal.ofReal (‖interpolationLow f (L*t) x‖^2)∂μ
  let Q:=fun t:ℝ=>ENNReal.ofReal (2*A)/ENNReal.ofReal t*H t+
    ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2*J t
  apply (actual_ennreal_layercake_rpow_le μ hU (by linarith) Q hDist).trans
  have hEq:(∫⁻t in Ioi 0,Q t*ENNReal.ofReal (p*t^(p-1)))=
    ∫⁻t in Ioi 0,ENNReal.ofReal (2*A*p)*(ENNReal.ofReal (t^(p-2))*H t)+
      ENNReal.ofReal (4*B^2*p)*(ENNReal.ofReal (t^(p-3))*J t):=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold Q
    rw [add_mul]
    calc
      _=(ENNReal.ofReal (2*A)/ENNReal.ofReal t*ENNReal.ofReal (p*t^(p-1)))*H t+
          (ENNReal.ofReal (4*B^2)/(ENNReal.ofReal t)^2*ENNReal.ofReal (p*t^(p-1)))*J t:=by ac_rfl
      _=_:=by rw [actual_interp_coeff_high hA hp ht,actual_interp_coeff_low hB hp ht];ac_rfl
  rw [hEq]
  have hHm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))*H t):=
    (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-2))) from (measurable_id.pow_const _).ennreal_ofReal).mul
      (interpolationHigh_mass_measurable μ hf L)
  have hJm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-3))*J t):=
    (show Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-3))) from (measurable_id.pow_const _).ennreal_ofReal).mul
      (interpolationLow_mass_measurable μ hf L)
  have hH':Measurable (fun t:ℝ=>ENNReal.ofReal (2*A*p)*(ENNReal.ofReal (t^(p-2))*H t)):=measurable_const.mul hHm
  rw [lintegral_add_left hH',lintegral_const_mul _ hHm,lintegral_const_mul _ hJm]
  change ENNReal.ofReal (2*A*p)*(∫⁻t in Ioi 0,ENNReal.ofReal (t^(p-2))*(∫⁻x,ENNReal.ofReal ‖interpolationHigh f (L*t) x‖∂μ))+
    ENNReal.ofReal (4*B^2*p)*(∫⁻t in Ioi 0,ENNReal.ofReal (t^(p-3))*(∫⁻x,ENNReal.ofReal (‖interpolationLow f (L*t) x‖^2)∂μ))≤_
  rw [actual_interp_tonelli_high μ hf hp hL,actual_interp_tonelli_low μ hf hp hp2 hL,
    ←mul_assoc,←mul_assoc,←add_mul]
  rw [←ENNReal.ofReal_mul (by positivity:0≤2*A*p),←ENNReal.ofReal_mul (by positivity:0≤4*B^2*p),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show 2*A*p*(L^(1-p)/(p-1))+4*B^2*p*(L^(2-p)/(2-p))=
    actualInterpPowerConstant p*A^(2-p)*B^(2*p-2) from actual_interp_balanced_coeff hA hB hp hp2]
end
end R604
