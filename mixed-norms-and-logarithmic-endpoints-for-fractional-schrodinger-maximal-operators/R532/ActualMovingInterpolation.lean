module
public import R532.ActualMovingNormalizedTail
public import R532.ActualMovingGeometry
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMoving_normalized_power {α s p p₀ p₁ q q₀ q₁ ell:ℝ}
    (hα:0<α)(hs:0<s)(hp₀:0<p₀)(hp0p:p₀<p)(hpp1:p<p₁)
    (hq₀:p₀≤q₀)(hq₁:p₁≤q₁)(hq0q:q₀<q)(hqq1:q<q₁)(hell:0<ell)
    (hI₀:q-q₀=ell*(p-p₀)*(q₀/p₀))(hI₁:q₁-q=ell*(p₁-p)*(q₁/p₁))
    (W₀:ActualMovingWeak α s p₀ q₀)(W₁:ActualMovingWeak α s p₁ q₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀g:SchwartzMap ℝ ℂ,(∫⁻x,‖g x‖ₑ^p)≤1→
      (∫⁻x,(actualEndpointMaximal α s 0 0 0 g x)^q)≤K:=by
  obtain ⟨C₀,hC₀,H₀⟩:=W₀
  obtain ⟨C₁,hC₁,H₁⟩:=W₁
  have hp:0<p:=hp₀.trans hp0p
  have hq:0<q:=hp₀.trans_le hq₀ |>.trans hq0q
  have hq₀':0<q₀:=hp₀.trans_le hq₀
  have hq₁':0<q₁:=hq.trans hqq1
  let A:ℝ≥0∞:=(2*C₀)^q₀
  let B:ℝ≥0∞:=((2*C₁)^q₁*ENNReal.ofReal ((2:ℝ)^((p₁-p)*(q₁/p₁-1))))
  have hA:A≠⊤:=ENNReal.rpow_ne_top_of_nonneg hq₀'.le (ENNReal.mul_ne_top (by norm_num) hC₀)
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq₁'.le (ENNReal.mul_ne_top (by norm_num) hC₁)) ENNReal.ofReal_ne_top
  let K:ℝ≥0∞:=ENNReal.ofReal q*(A*ENNReal.ofReal (1/(ell*(p-p₀)))+
    B*ENNReal.ofReal ((2:ℝ)^(p₁-p)/(ell*(p₁-p))))
  have hK:K≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hA ENNReal.ofReal_ne_top,ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top⟩)
  refine ⟨K,hK,?_⟩
  intro g hg
  let M:=actualEndpointMaximal α s 0 0 0 g
  have hM:Measurable M:=actualEndpointMaximal_measurable hα hs 0 0 0 g
  obtain ⟨D,hD,hDM⟩:=actualEndpoint_zeroLog_uniform_bound hα hs g
  have hFin(x:ℝ):M x≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hDM x)
  let F:ℝ→ℂ:=fun x=>(M x).toReal
  have hF:Measurable F:=Complex.continuous_ofReal.measurable.comp hM.ennreal_toReal
  have he(x:ℝ):ENNReal.ofReal ‖F x‖=M x:=by unfold F;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hFin x)]
  have hPow(x:ℝ):‖F x‖ₑ^q=(M x)^q:=by rw [←ofReal_norm,he]
  have hSet(t:ℝ)(ht:0<t):{x|t<‖F x‖}={x|ENNReal.ofReal t<M x}:=by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←he x,ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
  have hTail(t:ℝ)(ht:0<t):volume {x|t<‖F x‖}≤
      A*ENNReal.ofReal (t^(-q₀+ell*(p₀-p)*(q₀/p₀-1)))*highPower volume g p₀ (t^ell)+
      B*ENNReal.ofReal (t^(-q₁+ell*(p₁-p)*(q₁/p₁-1)))*lowPower volume g p₁ (2*t^ell):=by
    rw [hSet t ht]
    exact actualMoving_weak_tail hα hs hp₀ hp0p hpp1 hq₀ hq₁ hell hC₀ hC₁ H₀ H₁ g hg t ht
  rw [←show (∫⁻x,‖F x‖ₑ^q)=∫⁻x,(M x)^q from lintegral_congr hPow,layercake_power_actual volume hF hq]
  have hExp₀: -q₀+ell*(p₀-p)*(q₀/p₀-1)+(q-1)=ell*(p-p₀)-1:=by
    calc
      _=q-q₀-ell*(p-p₀)*(q₀/p₀)+ell*(p-p₀)-1:=by ring
      _=_:=by rw [hI₀];ring
  have hExp₁: -q₁+ell*(p₁-p)*(q₁/p₁-1)+(q-1)= -ell*(p₁-p)-1:=by
    calc
      _=-(q₁-q)+ell*(p₁-p)*(q₁/p₁)-ell*(p₁-p)-1:=by ring
      _=_:=by rw [hI₁];ring
  have hAux:∀ᵐt∂volume.restrict (Ioi (0:ℝ)),volume {x|t<‖F x‖}*ENNReal.ofReal (q*t^(q-1))≤
      (ENNReal.ofReal q*A)*(ENNReal.ofReal (t^(ell*(p-p₀)-1))*highPower volume g p₀ (t^ell))+
      (ENNReal.ofReal q*B)*(ENNReal.ofReal (t^(-ell*(p₁-p)-1))*lowPower volume g p₁ (2*t^ell)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=ht
    refine (mul_le_mul_left (hTail t ht) _).trans_eq ?_
    rw [ENNReal.ofReal_mul hq.le,add_mul]
    have hPow₀:ENNReal.ofReal (t^(-q₀+ell*(p₀-p)*(q₀/p₀-1)))*ENNReal.ofReal (t^(q-1))=
        ENNReal.ofReal (t^(ell*(p-p₀)-1)):=by rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),←Real.rpow_add ht0,hExp₀]
    have hPow₁:ENNReal.ofReal (t^(-q₁+ell*(p₁-p)*(q₁/p₁-1)))*ENNReal.ofReal (t^(q-1))=
        ENNReal.ofReal (t^(-ell*(p₁-p)-1)):=by rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),←Real.rpow_add ht0,hExp₁]
    congr 1
    · calc
        _=(ENNReal.ofReal q*A)*((ENNReal.ofReal (t^(-q₀+ell*(p₀-p)*(q₀/p₀-1)))*ENNReal.ofReal (t^(q-1)))*highPower volume g p₀ (t^ell)):=by ac_rfl
        _=_:=by rw [hPow₀]
    · calc
        _=(ENNReal.ofReal q*B)*((ENNReal.ofReal (t^(-q₁+ell*(p₁-p)*(q₁/p₁-1)))*ENNReal.ofReal (t^(q-1)))*lowPower volume g p₁ (2*t^ell)):=by ac_rfl
        _=_:=by rw [hPow₁]
  have hG₀:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(ell*(p-p₀)-1))*highPower volume g p₀ (t^ell)):=
    (measurable_id.pow_const _).ennreal_ofReal.mul ((highPower_measurable volume g.continuous.measurable p₀).comp (measurable_id.pow_const _))
  have hG₁:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(-ell*(p₁-p)-1))*lowPower volume g p₁ (2*t^ell)):=
    (measurable_id.pow_const _).ennreal_ofReal.mul ((lowPower_measurable volume g.continuous.measurable p₁).comp (measurable_const.mul (measurable_id.pow_const _)))
  refine (lintegral_mono_ae hAux).trans ?_
  have hG₀':Measurable (fun t:ℝ=>(ENNReal.ofReal q*A)*(ENNReal.ofReal (t^(ell*(p-p₀)-1))*highPower volume g p₀ (t^ell))):=measurable_const.mul hG₀
  rw [lintegral_add_left hG₀',lintegral_const_mul _ hG₀,lintegral_const_mul _ hG₁,
    actualMoving_high_layer hp₀ hp0p hell g g.continuous.measurable,
    actualMoving_low_layer hp hpp1 hell g g.continuous.measurable]
  refine (add_le_add (mul_le_mul_right (mul_le_mul_right hg _) _) (mul_le_mul_right (mul_le_mul_right hg _) _)).trans_eq ?_
  unfold K
  simp only [mul_one,mul_add,mul_assoc]

theorem actualMoving_multiplier_real_smul {α s:ℝ}(t x c:ℝ)(g:SchwartzMap ℝ ℂ):
    actualEndpointMultiplier α s 0 0 0 t x ((c:ℂ) • g)=
      (c:ℂ)*actualEndpointMultiplier α s 0 0 0 t x g:=by
  unfold actualEndpointMultiplier
  rw [←mul_div_assoc,←integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    dsimp only
    unfold actualEndpointFourier
    rw [FourierTransform.fourier_smul]
    simp only [SchwartzMap.smul_apply,smul_eq_mul]
    ring

theorem actualMoving_maximal_real_smul (α s c:ℝ)(hc:0≤c)(g:SchwartzMap ℝ ℂ):
    actualEndpointMaximal α s 0 0 0 ((c:ℂ) • g)=ENNReal.ofReal c • actualEndpointMaximal α s 0 0 0 g:=by
  funext x
  unfold actualEndpointMaximal
  simp_rw [actualMoving_multiplier_real_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,ENNReal.ofReal_mul hc]
  change _=ENNReal.ofReal c*(⨆q:ℚ,ENNReal.ofReal ‖actualEndpointMultiplier α s 0 0 0 (actualEndpointTime (q:ℝ)) x g‖)
  rw [ENNReal.mul_iSup]

theorem actualMoving_strong_interpolation {α s p p₀ p₁ q q₀ q₁ ell:ℝ}
    (hα:0<α)(hs:0<s)(hp₀:0<p₀)(hp0p:p₀<p)(hpp1:p<p₁)
    (hq₀:p₀≤q₀)(hq₁:p₁≤q₁)(hq0q:q₀<q)(hqq1:q<q₁)(hell:0<ell)
    (hI₀:q-q₀=ell*(p-p₀)*(q₀/p₀))(hI₁:q₁-q=ell*(p₁-p)*(q₁/p₁))
    (W₀:ActualMovingWeak α s p₀ q₀)(W₁:ActualMovingWeak α s p₁ q₁):
    ActualMovingStrong α s p q:=by
  obtain ⟨K,hK,H⟩:=actualMoving_normalized_power hα hs hp₀ hp0p hpp1 hq₀ hq₁ hq0q hqq1 hell hI₀ hI₁ W₀ W₁
  have hp:0<p:=hp₀.trans hp0p
  have hq:0<q:=(hp₀.trans_le hq₀).trans hq0q
  let L:=K^(1/q)
  have hL:L≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  refine ⟨1+L.toReal,by positivity,?_⟩
  intro g
  let A:=eLpNorm g (ENNReal.ofReal p) volume
  have hG:MemLp g (ENNReal.ofReal p) volume:=g.memLp _ (ENNReal.ofReal_ne_zero_iff.mpr hp) volume
  have hA:A≠⊤:=hG.eLpNorm_lt_top.ne
  by_cases hAz:A=0
  · have hAE:(g:ℝ→ℂ)=ᵐ[volume] 0:=(eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hp)).mp hAz
    have hg:g=0:=by
      ext x
      exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hAE g.continuous continuous_zero) x
    subst g
    have HZ:=actualMoving_maximal_real_smul α s 0 (by norm_num) (0:SchwartzMap ℝ ℂ)
    simp only [Complex.ofReal_zero,zero_smul,ENNReal.ofReal_zero] at HZ
    rw [HZ];simp
  let a:=A.toReal
  have ha:0<a:=ENNReal.toReal_pos hAz hA
  let f:SchwartzMap ℝ ℂ:=(a⁻¹:ℂ) • g
  have hFA:eLpNorm f (ENNReal.ofReal p) volume=1:=by
    change eLpNorm ((a⁻¹:ℂ) • (g:ℝ→ℂ)) _ _=1
    rw [eLpNorm_const_smul,←ofReal_norm,←Complex.ofReal_inv,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      ENNReal.ofReal_inv_of_pos ha,show ENNReal.ofReal a=A from ENNReal.ofReal_toReal hA]
    exact ENNReal.inv_mul_cancel hAz hA
  have hFP:(∫⁻x,‖f x‖ₑ^p)≤1:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top f.continuous.aestronglyMeasurable,ENNReal.toReal_ofReal hp.le] at hFA
    have HH:=ENNReal.rpow_le_rpow hFA.le hp.le
    rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp [hp.ne'],ENNReal.rpow_one,ENNReal.one_rpow] at HH
    exact HH
  have hFQ:eLpNorm (actualEndpointMaximal α s 0 0 0 f) (ENNReal.ofReal q) volume≤L:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top (actualEndpointMaximal_measurable hα hs 0 0 0 f).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq.le]
    exact ENNReal.rpow_le_rpow (H f hFP) (by positivity)
  have hg:g=(a:ℂ) • f:=by
    unfold f;rw [smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,mul_inv_cancel₀ ha.ne',Complex.ofReal_one,one_smul]
  have hMs:actualEndpointMaximal α s 0 0 0 g=(fun x=>ENNReal.ofReal a*actualEndpointMaximal α s 0 0 0 f x):=by
    rw [hg,actualMoving_maximal_real_smul _ _ _ ha.le]
    rfl
  rw [hMs,eLpNorm_const_mul_ennreal (actualEndpointMaximal_measurable hα hs 0 0 0 f).aestronglyMeasurable]
  have H':ENNReal.ofReal a*L≤ENNReal.ofReal (1+L.toReal)*A:=by
    rw [show ENNReal.ofReal a=A from ENNReal.ofReal_toReal hA,mul_comm A]
    exact mul_le_mul_left ((le_of_eq (ENNReal.ofReal_toReal hL).symm).trans (ENNReal.ofReal_le_ofReal (by linarith))) _
  exact (mul_le_mul_right hFQ _).trans H'

theorem actualMoving_strong_of_boundary {α:ℝ}(hα:0<α)(hα1:α<1)(H:ActualMovingEndpointLaw α)
    {p q:ℝ}(h:ActualMovingInterior p q):ActualMovingStrong α (actualMovingOrder α p q) p q:=by
  obtain ⟨p₀,p₁,q₀,q₁,ell,h₀,h₁,hp0p,hpp1,hq0q,hqq1,hell,hO₀,hO₁,hI₀,hI₁⟩:=actualMoving_neighbours hα hα1 h
  have W₀:=actualMoving_weak_of_boundary hα hα1 H h₀
  have W₁:=actualMoving_weak_of_boundary hα hα1 H h₁
  rw [hO₀] at W₀
  rw [hO₁] at W₁
  exact actualMoving_strong_interpolation hα ((actualMovingOrder_strict hα hα1 h).1.trans (actualMovingOrder_strict hα hα1 h).2.1)
    (by linarith [h₀.1]) hp0p hpp1 h₀.2.2.1.le h₁.2.2.1.le hq0q hqq1 hell hI₀ hI₁ W₀ W₁

end
end R532
