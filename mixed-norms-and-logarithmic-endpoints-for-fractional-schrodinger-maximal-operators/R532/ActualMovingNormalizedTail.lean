module
public import R532.ActualMovingTailLayer
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMoving_highPower_cap {p r a:ℝ}(hr:0<r)(hp:r<p)(ha:0<a)
    (f:ℝ→ℂ)(hf:Measurable f)(hP:(∫⁻x,‖f x‖ₑ^p)≤1):
    highPower volume f r a≤ENNReal.ofReal (a^(r-p)):=by
  unfold highPower
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (a^(r-p))*‖f x‖ₑ^p) fun x=>?_).trans ?_
  · by_cases h:a<‖f x‖
    · rw [if_pos h]
      have hN:0<‖f x‖:=ha.trans h
      have H: ‖f x‖^r≤a^(r-p)*‖f x‖^p:=by
        calc
          _=‖f x‖^(r-p)*‖f x‖^p:=by rw [←Real.rpow_add hN,show r-p+p=r by ring]
          _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha h.le (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
      change ‖f x‖ₑ^r≤ENNReal.ofReal (a^(r-p))*‖f x‖ₑ^p
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg hN.le hr.le,ENNReal.ofReal_rpow_of_nonneg hN.le (by linarith:0≤p),←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal H
    · rw [if_neg h];exact bot_le
  · rw [lintegral_const_mul _ (hf.eNorm.pow_const p)]
    exact (mul_le_mul_right hP _).trans_eq (mul_one _)

theorem actualMoving_lowPower_cap {p r a:ℝ}(hp:0<p)(hr:p<r)(ha:0<a)
    (f:ℝ→ℂ)(hf:Measurable f)(hP:(∫⁻x,‖f x‖ₑ^p)≤1):
    lowPower volume f r a≤ENNReal.ofReal (a^(r-p)):=by
  unfold lowPower
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (a^(r-p))*‖f x‖ₑ^p) fun x=>?_).trans ?_
  · by_cases h:‖f x‖≤a
    · rw [if_pos h]
      have H:‖f x‖^r≤a^(r-p)*‖f x‖^p:=by
        calc
          _=‖f x‖^(r-p)*‖f x‖^p:=by rw [←Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hp.le,show r-p+p=r by ring]
          _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) h (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
      change ‖f x‖ₑ^r≤ENNReal.ofReal (a^(r-p))*‖f x‖ₑ^p
      rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤r),ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal H
    · rw [if_neg h];exact bot_le
  · rw [lintegral_const_mul _ (hf.eNorm.pow_const p)]
    exact (mul_le_mul_right hP _).trans_eq (mul_one _)

theorem actualMoving_power_cap {X:ℝ≥0∞}{A:ℝ}(hA:0<A)(hX:X≤ENNReal.ofReal A){r:ℝ}(hr:1≤r):
    X^r≤ENNReal.ofReal (A^(r-1))*X:=by
  have hR:0≤r-1:=sub_nonneg.mpr hr
  calc
    _=X^(r-1)*X^(1:ℝ):=by rw [←ENNReal.rpow_add_of_nonneg _ _ hR zero_le_one,show r-1+1=r by ring]
    _=X^(r-1)*X:=by rw [ENNReal.rpow_one]
    _≤_:=by
      rw [←ENNReal.ofReal_rpow_of_nonneg hA.le hR]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hX hR) _

theorem actualMoving_weak_tail {α s p p₀ p₁ q₀ q₁ ell:ℝ}
    (hα:0<α)(hs:0<s)(hp₀:0<p₀)(hp0p:p₀<p)(hpp1:p<p₁)
    (hq₀:p₀≤q₀)(hq₁:p₁≤q₁)(hell:0<ell)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (H₀:∀g:SchwartzMap ℝ ℂ,∀t>0,volume {x|ENNReal.ofReal t<actualEndpointMaximal α s 0 0 0 g x}≤(C₀*eLpNorm g (ENNReal.ofReal p₀) volume/ENNReal.ofReal t)^q₀)
    (H₁:∀g:SchwartzMap ℝ ℂ,∀t>0,volume {x|ENNReal.ofReal t<actualEndpointMaximal α s 0 0 0 g x}≤(C₁*eLpNorm g (ENNReal.ofReal p₁) volume/ENNReal.ofReal t)^q₁)
    (g:SchwartzMap ℝ ℂ)(hP:(∫⁻x,‖g x‖ₑ^p)≤1)(t:ℝ)(ht:0<t):
    volume {x|ENNReal.ofReal t<actualEndpointMaximal α s 0 0 0 g x}≤
      (2*C₀)^q₀*ENNReal.ofReal (t^(-q₀+ell*(p₀-p)*(q₀/p₀-1)))*highPower volume g p₀ (t^ell)+
      ((2*C₁)^q₁*ENNReal.ofReal ((2:ℝ)^((p₁-p)*(q₁/p₁-1))))*
        ENNReal.ofReal (t^(-q₁+ell*(p₁-p)*(q₁/p₁-1)))*lowPower volume g p₁ (2*t^ell):=by
  let a:=t^ell
  have ha:0<a:=Real.rpow_pos_of_pos ht _
  let f₀:=actualMovingHigh ha g
  let f₁:=actualMovingLow ha g
  have hSubset:{x|ENNReal.ofReal t<actualEndpointMaximal α s 0 0 0 g x}⊆
      {x|ENNReal.ofReal (t/2)<actualEndpointMaximal α s 0 0 0 f₀ x}∪
      {x|ENNReal.ofReal (t/2)<actualEndpointMaximal α s 0 0 0 f₁ x}:=by
    intro x hx
    by_contra h
    have H:=not_or.mp h
    have h₀:actualEndpointMaximal α s 0 0 0 f₀ x≤ENNReal.ofReal (t/2):=le_of_not_gt H.1
    have h₁:actualEndpointMaximal α s 0 0 0 f₁ x≤ENNReal.ofReal (t/2):=le_of_not_gt H.2
    have hum:=actualMoving_maximal_add hα hs f₀ f₁ x
    rw [actualMovingAmplitude_add] at hum
    have H':actualEndpointMaximal α s 0 0 0 g x≤ENNReal.ofReal t:=hum.trans ((add_le_add h₀ h₁).trans_eq (by rw [←ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring]))
    exact (not_lt_of_ge H') hx
  have hp₁:0<p₁:=by linarith
  have hq₀':0<q₀:=hp₀.trans_le hq₀
  have hq₁':0<q₁:=hp₁.trans_le hq₁
  have hr₀:1≤q₀/p₀:=(one_le_div hp₀).mpr hq₀
  have hr₁:1≤q₁/p₁:=(one_le_div hp₁).mpr hq₁
  have hA₀: (C₀*eLpNorm f₀ (ENNReal.ofReal p₀) volume/ENNReal.ofReal (t/2))^q₀≤
      (2*C₀)^q₀*ENNReal.ofReal (t^(-q₀+ell*(p₀-p)*(q₀/p₀-1)))*highPower volume g p₀ a:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top f₀.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₀.le,div_eq_mul_inv,ENNReal.mul_rpow_of_nonneg _ _ hq₀'.le,ENNReal.mul_rpow_of_nonneg _ _ hq₀'.le,
      ←ENNReal.rpow_mul,show (1/p₀)*q₀=q₀/p₀ by ring]
    let W:=highPower volume g p₀ a
    have hW:=actualMoving_highPower_cap hp₀ hp0p ha g g.continuous.measurable hP
    have hB:=actualMoving_power_cap (Real.rpow_pos_of_pos ha _) hW hr₀
    have hF:=actualMovingAmplitude_high_power ha hp₀ g
    have H:= (ENNReal.rpow_le_rpow hF (by positivity:0≤q₀/p₀)).trans hB
    refine (mul_le_mul_left (mul_le_mul_right H _) _).trans_eq ?_
    change C₀^q₀*(ENNReal.ofReal ((a^(p₀-p))^(q₀/p₀-1))*W)*(ENNReal.ofReal (t/2))⁻¹^q₀=_
    have hInv:(ENNReal.ofReal (t/2))⁻¹^q₀=ENNReal.ofReal (2^q₀*t^(-q₀)):=by
      rw [←ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₀'.le]
      congr 1
      rw [inv_div,Real.div_rpow (by norm_num) ht.le,Real.rpow_neg ht.le,div_eq_mul_inv]
    rw [hInv,ENNReal.mul_rpow_of_nonneg _ _ hq₀'.le]
    have hExp:(a^(p₀-p))^(q₀/p₀-1)=t^(ell*(p₀-p)*(q₀/p₀-1)):=by unfold a;rw [←Real.rpow_mul (by positivity),←Real.rpow_mul ht.le];congr 1;ring
    rw [hExp,ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (by norm_num:0≤(2:ℝ)) hq₀'.le]
    calc
      _=(2:ℝ≥0∞)^q₀*C₀^q₀*(ENNReal.ofReal (t^(-q₀))*ENNReal.ofReal (t^(ell*(p₀-p)*(q₀/p₀-1))))*W:=by norm_num;ac_rfl
      _=_:=by rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add ht] <;> ring_nf
  have hA₁:(C₁*eLpNorm f₁ (ENNReal.ofReal p₁) volume/ENNReal.ofReal (t/2))^q₁≤
      ((2*C₁)^q₁*ENNReal.ofReal ((2:ℝ)^((p₁-p)*(q₁/p₁-1))))*
        ENNReal.ofReal (t^(-q₁+ell*(p₁-p)*(q₁/p₁-1)))*lowPower volume g p₁ (2*a):=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp₁) ENNReal.ofReal_ne_top f₁.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₁.le,div_eq_mul_inv,ENNReal.mul_rpow_of_nonneg _ _ hq₁'.le,ENNReal.mul_rpow_of_nonneg _ _ hq₁'.le,
      ←ENNReal.rpow_mul,show (1/p₁)*q₁=q₁/p₁ by ring]
    let W:=lowPower volume g p₁ (2*a)
    have hW:=actualMoving_lowPower_cap (hp₀.trans hp0p) hpp1 (by positivity:0<2*a) g g.continuous.measurable hP
    have hB:=actualMoving_power_cap (Real.rpow_pos_of_pos (by positivity:0<2*a) _) hW hr₁
    have hF:=actualMovingAmplitude_low_power ha hp₁ g
    have H:= (ENNReal.rpow_le_rpow hF (by positivity:0≤q₁/p₁)).trans hB
    refine (mul_le_mul_left (mul_le_mul_right H _) _).trans_eq ?_
    change C₁^q₁*(ENNReal.ofReal (((2*a)^(p₁-p))^(q₁/p₁-1))*W)*(ENNReal.ofReal (t/2))⁻¹^q₁=_
    have hInv:(ENNReal.ofReal (t/2))⁻¹^q₁=ENNReal.ofReal (2^q₁*t^(-q₁)):=by
      rw [←ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) hq₁'.le]
      congr 1
      rw [inv_div,Real.div_rpow (by norm_num) ht.le,Real.rpow_neg ht.le,div_eq_mul_inv]
    have hExp:((2*a)^(p₁-p))^(q₁/p₁-1)=(2:ℝ)^((p₁-p)*(q₁/p₁-1))*t^(ell*(p₁-p)*(q₁/p₁-1)):=by
      rw [←Real.rpow_mul (by positivity),Real.mul_rpow (by norm_num) ha.le]
      unfold a
      rw [←Real.rpow_mul ht.le] <;> ring
    rw [hInv,hExp,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.mul_rpow_of_nonneg _ _ hq₁'.le]
    calc
      _=(2:ℝ≥0∞)^q₁*C₁^q₁*ENNReal.ofReal ((2:ℝ)^((p₁-p)*(q₁/p₁-1)))*
        (ENNReal.ofReal (t^(-q₁))*ENNReal.ofReal (t^(ell*(p₁-p)*(q₁/p₁-1))))*W:=by
          rw [←ENNReal.ofReal_rpow_of_nonneg (by norm_num:0≤(2:ℝ)) hq₁'.le];norm_num;ac_rfl
      _=_:=by rw [←ENNReal.ofReal_mul (by positivity),←Real.rpow_add ht] <;> ring_nf
  exact (measure_mono hSubset).trans ((measure_union_le _ _).trans (add_le_add ((H₀ f₀ _ (by positivity)).trans hA₀)
    ((H₁ f₁ _ (by positivity)).trans hA₁)))

end
end R532
