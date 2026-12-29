module
public import R532.Gliding.MainSingularShellDual

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

theorem mainSingularInverseWeight_large {γ:ℝ}(hγ:γ≤1)(B:ℝ)(hB:0<B):
    ∃M≥Real.exp 1,B≤∫ x in Ioc (Real.exp 1) M,shortInverseWeight γ x:=by
  obtain ⟨c,hc,hC⟩:=shortInverseWeight_compare (γ:=1) (by norm_num)
  let M:=Real.exp (Real.exp (B/c))
  have hM:Real.exp 1≤M:=Real.exp_le_exp.mpr (Real.one_le_exp (div_nonneg hB.le hc.le))
  have hA:1<Real.exp 1:=Real.one_lt_exp_iff.mpr (by norm_num)
  have hC':ContinuousOn (shortLogDensity 1) (Icc (Real.exp 1) M):=by
    unfold shortLogDensity
    have H:ContinuousOn (fun x:ℝ=>Real.log x) (Icc (Real.exp 1) M):=continuousOn_id.log (fun x hx=>(zero_lt_one.trans (hA.trans_le hx.1)).ne')
    have hV:ContinuousOn (fun x:ℝ=>x⁻¹) (Icc (Real.exp 1) M):=continuousOn_id.inv₀ (fun x hx=>(zero_lt_one.trans (hA.trans_le hx.1)).ne')
    exact hV.mul (H.rpow_const (fun x hx=>Or.inl (Real.log_pos (hA.trans_le hx.1)).ne'))
  have hI:IntegrableOn (shortLogDensity 1) (Ioc (Real.exp 1) M):=hC'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD(x:ℝ)(hx:x∈uIcc (Real.exp 1) M):HasDerivAt (fun x:ℝ=>Real.log (Real.log x)) (shortLogDensity 1 x) x:=by
    rw [uIcc_of_le hM] at hx
    have hL:0<Real.log x:=Real.log_pos (hA.trans_le hx.1)
    have H:= (Real.hasDerivAt_log (zero_lt_one.trans (hA.trans_le hx.1)).ne').log hL.ne'
    convert H using 1
    unfold shortLogDensity
    rw [Real.rpow_neg_one,div_eq_mul_inv]
  have hEq:(∫x in Ioc (Real.exp 1) M,shortLogDensity 1 x)=B/c:=by
    rw [←intervalIntegral.integral_of_le hM,intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hC'.intervalIntegrable_of_Icc hM)]
    unfold M
    rw [Real.log_exp,Real.log_exp,Real.log_exp,Real.log_one,sub_zero]
  have hInt:IntegrableOn (shortInverseWeight γ) (Ioc (Real.exp 1) M):=
    (shortInverseWeight_continuous γ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine ⟨M,hM,?_⟩
  calc
    _=c*(∫x in Ioc (Real.exp 1) M,shortLogDensity 1 x):=by rw [hEq];field_simp
    _≤_:=by
      rw [←integral_const_mul]
      apply integral_mono_ae (hI.const_mul c) hInt
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      refine (hC x hx.1.le).1.trans ?_
      unfold shortInverseWeight
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (actualLogLevel_ge_one 1 _) (by linarith)) (inv_nonneg.mpr (zero_le_one.trans (actualJapanese_ge_one _)))

theorem mainSingular_ray_s1_zero (α γ t x:ℝ)(ξ:ℝ):
    actualFractionalPhysicalRayIntegrand α 1 1 γ 0 0 t x ξ=(shortInverseWeight γ ξ:ℂ)*actualPhaseExp (fun y=>1*x*y+t*|y|^α) ξ:=by
  unfold actualFractionalPhysicalRayIntegrand shortInverseWeight actualLogWeight
  rw [Real.rpow_neg_one,Real.rpow_zero,Real.rpow_zero,mul_one,mul_one,div_eq_mul_inv,←Real.rpow_neg (actualLogLevel_pos 1 ξ).le]

theorem mainSingularTest_origin_lower {α γ M:ℝ}(hM:Real.exp 1≤M):
    (∫x in Ioc (Real.exp 1) M,shortInverseWeight γ x)/(2*Real.pi)≤
      ‖actualEndpointMultiplier α 1 γ 0 0 0 0 (mainSingularTest M ((Real.exp_pos 1).trans_le hM))‖:=by
  have hM0:0<M:=(Real.exp_pos 1).trans_le hM
  rw [mainSingularTest_observe,actualSmoothTruncatedKernel]
  let W:=fun ξ:ℝ=>glideCutoff (ξ/M)*shortInverseWeight γ ξ
  have hW:Continuous W:=(glideCutoff_smooth.continuous.comp (continuous_id.div_const _)).mul (shortInverseWeight_continuous γ)
  have hP:∀x,0≤W x:=fun x=>mul_nonneg (glideCutoff_bounds _).1 (shortInverseWeight_pos γ x).le
  have hE:(∫ξ in -(M*2)..M*2,(glideCutoff (ξ/M):ℂ)*actualFractionalPhysicalRayIntegrand α 1 1 γ 0 0 0 0 ξ)=
      ((∫ξ in -(M*2)..M*2,W ξ:ℝ):ℂ):=by
    rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro ξ _
    dsimp only
    rw [mainSingular_ray_s1_zero]
    unfold actualPhaseExp
    simp only [mul_zero,zero_mul,add_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,W,Complex.ofReal_mul]
  rw [hE,norm_div,Complex.norm_real,Complex.norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  have hI:IntegrableOn W (Ioc (-(M*2)) (M*2)):=hW.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hBound:0≤∫ξ in -(M*2)..M*2,W ξ:=by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact integral_nonneg hP
  rw [Real.norm_of_nonneg hBound]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _=(∫ξ in Ioc (Real.exp 1) M,W ξ):=by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro ξ hξ
      have hξ0:0<ξ:=(Real.exp_pos 1).trans hξ.1
      unfold W
      rw [glideCutoff_one (by rw [abs_div,abs_of_pos hM0,abs_of_pos hξ0];exact (div_le_one hM0).mpr hξ.2),one_mul]
    _≤_:=by
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_mono_set hI (ae_of_all _ hP)
      exact ae_of_all _ (fun ξ hξ=>⟨by linarith [hξ.1,Real.exp_pos 1],by linarith [hξ.2]⟩)

theorem mainSingular_strict_infty {α γ:ℝ}(hα:0<α){U:Set ℝ}(hU:IsOpen U)(hne:U.Nonempty)
    (H:actualMixedWeakBound α 1 γ 0 0 1 ∞ U):1<γ:=by
  by_contra! hγ
  obtain ⟨c,hc⟩:=hne
  obtain ⟨C,hC,hPoint⟩:=mainSingularWeak_point hα (s:=1) zero_lt_one (t:=0) (by norm_num) hU H
  let B:=2*Real.pi*(C*shortCutoffTestL1+1)
  have hB:0<B:=by positivity [shortCutoffTestL1_pos]
  obtain ⟨M,hM,hMass⟩:=mainSingularInverseWeight_large hγ B hB
  let f:=mainSingularTest M ((Real.exp_pos 1).trans_le hM)
  have H':=hPoint (f.compSubConstCLM ℂ c) c hc
  rw [actualMixedInput_translate_evolution,sub_self,actualMixedInput_translate_norm,mainSingularTest_norm,←ENNReal.ofReal_mul hC.le,←ofReal_norm] at H'
  have HH:‖actualEndpointMultiplier α 1 γ 0 0 0 0 f‖≤C*shortCutoffTestL1:=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le shortCutoffTestL1_pos.le)).mp H'
  have hL:=mainSingularTest_origin_lower (α:=α) (γ:=γ) hM
  have hL':B/(2*Real.pi)≤C*shortCutoffTestL1:=(div_le_div_of_nonneg_right hMass (by positivity)).trans (hL.trans HH)
  unfold B at hL'
  have hb:0<2*Real.pi:=by positivity
  exact (not_le_of_gt (by linarith : C*shortCutoffTestL1<C*shortCutoffTestL1+1)) (by rwa [mul_comm (2*Real.pi),mul_div_cancel_right₀ _ hb.ne'] at hL')

theorem mainSingular_infty_upper {α γ:ℝ}(hα:0<α)(hγ:1<γ):
    mainSingularStrongBound α 1 γ 1 ∞ univ:=by
  let C:ℝ:=(∫ξ,shortInverseWeight γ ξ)/(2*Real.pi)+1
  have hC:0<C:=by unfold C;have H:0≤∫ξ,shortInverseWeight γ ξ:=integral_nonneg (fun ξ=>(shortInverseWeight_pos γ ξ).le);positivity
  refine ⟨C,hC,?_⟩
  intro f
  have hL:0≤∫x,‖f x‖:=integral_nonneg (fun _=>norm_nonneg _)
  have hF(ξ:ℝ):‖actualEndpointFourier f ξ‖≤∫x,‖f x‖:=by
    unfold actualEndpointFourier
    exact Real.norm_fourier_le_integral_norm f _
  have hObs(t x:ℝ):‖actualEndpointMultiplier α 1 γ 0 0 t x f‖≤C*(∫x,‖f x‖):=by
    unfold actualEndpointMultiplier
    rw [norm_div,Complex.norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
    have H:‖∫ξ,actualFractionalPhysicalRayIntegrand α 1 1 γ 0 0 t x ξ*actualEndpointFourier f ξ‖≤
        (∫ξ,shortInverseWeight γ ξ)*(∫x,‖f x‖):=by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [←integral_mul_const]
      apply integral_mono_of_nonneg (ae_of_all _ (fun ξ=>norm_nonneg _)) ((shortInverseWeight_integrable hγ).mul_const _)
      apply ae_of_all
      intro ξ
      dsimp only
      rw [mainSingular_ray_s1_zero,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (shortInverseWeight_pos γ ξ).le,
        actualPhaseExp_norm,mul_one]
      exact mul_le_mul_of_nonneg_left (hF ξ) (shortInverseWeight_pos γ ξ).le
    calc
      _≤((∫ξ,shortInverseWeight γ ξ)*(∫x,‖f x‖))/(2*Real.pi):=div_le_div_of_nonneg_right H (by positivity)
      _=((∫ξ,shortInverseWeight γ ξ)/(2*Real.pi))*(∫x,‖f x‖):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (by unfold C;linarith) hL
  unfold mainSingularStrongNorm
  rw [Measure.restrict_univ,eLpNorm_exponent_top]
  · rw [eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_of_ae_le _ ?_ (isCoboundedUnder_le_of_le (ae volume) (fun _=>bot_le))
    apply ae_of_all
    intro x
    unfold actualEndpointMaximal
    apply iSup_le
    intro t
    rw [eLpNorm_one_eq_lintegral_eNorm f.continuous.aestronglyMeasurable,←ofReal_integral_norm_eq_lintegral_eNorm f.integrable,←ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hObs _ x)
  · exact (actualEndpointMaximal_measurable hα (s:=1) zero_lt_one γ 0 0 f).aestronglyMeasurable

end
end R532
