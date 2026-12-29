module
public import R532.ActualBlowupSmoothPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBlowup_phase_integral_limit {α s γ c:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (hK:Integrable (actualFractionalKernel α s γ 0 0 1)):
    Tendsto (fun n:ℕ=>∫y,actualFractionalKernel α s γ 0 0 1 (c-y)*actualBlowupPhaseSchwartz hα s γ c n y)
      atTop (𝓝 ((∫y,‖actualFractionalKernel α s γ 0 0 1 (c-y)‖:ℝ):ℂ)):=by
  let K:=fun y=>actualFractionalKernel α s γ 0 0 1 (c-y)
  let f:=fun n=>actualBlowupPhaseSchwartz hα s γ c n
  have hI:Integrable K:=by
    have H:Integrable (fun y=>actualFractionalKernel α s γ 0 0 1 (c+y)):=
      (measurePreserving_add_left (volume:Measure ℝ) c).integrable_comp_of_integrable hK
    have H':= (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp_of_integrable H
    simpa only [K,Function.comp_def,sub_eq_add_neg] using H' 
  have hT:∀ᵐy∂(volume:Measure ℝ), Tendsto (fun n:ℕ=>K y*f n y) atTop (𝓝 (‖K y‖:ℂ)):=by
    filter_upwards [(volume:Measure ℝ).ae_ne c] with y hy
    by_cases hzero:K y=0
    · simp [hzero]
    · let Q:=fun n:ℕ=>actualSmoothTruncatedKernel actualEndpointCutoff 4 (n+1:ℝ) α s γ 0 0 1 (c-y)
      have hQ:Tendsto Q atTop (𝓝 (K y)):=
        (actual_kernel_smooth_limit hα hα1 hs (t:=1) (by norm_num) (sub_ne_zero.mpr hy.symm) γ 0 0
          actualEndpointCutoff (actualEndpointCutoff_smooth.of_le (by simp)) actualEndpointCutoff_even
          (a:=1) (S:=4) (by norm_num) (by norm_num)
          (fun z hz=>actualEndpointCutoff_one z (by rw [abs_of_nonneg hz.1];exact hz.2))).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hδ:Tendsto (fun n:ℕ=>1/(n+1:ℝ)) atTop (𝓝 0):=by
        apply (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
        intro n
        exact (one_div _).symm
      have hDen:Tendsto (fun n:ℕ=>Real.sqrt (‖Q n‖^2+1/(n+1:ℝ))) atTop (𝓝 ‖K y‖):=by
        have H:=Real.continuous_sqrt.continuousAt.tendsto.comp ((hQ.norm.pow 2).add hδ)
        rw [add_zero,Real.sqrt_sq (norm_nonneg (K y))] at H
        exact H.congr (fun n=>rfl)
      have hC:=Complex.continuous_conj.continuousAt.tendsto.comp hQ
      have hD:=Complex.continuous_ofReal.continuousAt.tendsto.comp hDen
      have hz:(‖K y‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzero)
      have H: Tendsto (fun n:ℕ=>K y*((starRingEnd ℂ) (Q n)/(Real.sqrt (‖Q n‖^2+1/(n+1:ℝ)):ℂ))) atTop
          (𝓝 (K y*((starRingEnd ℂ) (K y)/(‖K y‖:ℂ)))):=(hC.div hD hz).const_mul _
      have hEq:K y*((starRingEnd ℂ) (K y)/(‖K y‖:ℂ))=(‖K y‖:ℂ):=by
        rw [←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
        field_simp
      rw [hEq] at H
      apply H.congr'
      filter_upwards [actualBlowupGrowingCutoff_eventually_one (y-c)] with n hn
      change K y*((starRingEnd ℂ) (Q n)/(Real.sqrt (‖Q n‖^2+1/(n+1:ℝ)):ℂ))=
        K y*((actualBlowupGrowingCutoff n (y-c):ℂ)*actualBlowupSoftPhase (1/(n+1:ℝ)) (Q n))
      rw [hn,Complex.ofReal_one,one_mul]
      rfl
  have hM(n:ℕ):AEStronglyMeasurable (fun y=>K y*f n y) volume:=
    hI.aestronglyMeasurable.mul (f n).continuous.aestronglyMeasurable
  have hB(n:ℕ):∀ᵐ y∂(volume:Measure ℝ),‖K y*f n y‖≤‖K y‖:=ae_of_all _ fun y=>by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (actualBlowupPhaseSchwartz_bound hα s γ c n y) (norm_nonneg _)).trans_eq (mul_one _)
  have H:=tendsto_integral_of_dominated_convergence (fun y=>‖K y‖) hM hI.norm hB hT
  have E:(∫y,(‖K y‖:ℂ))=((∫y,‖K y‖:ℝ):ℂ):=integral_ofReal (𝕜:=ℂ)
  rw [E] at H
  exact H

theorem actualBlowup_continuous_time_one_bound {α s γ:ℝ}(hα:0<α)(hs:0<s)
    {U:Set ℝ}(hU:IsOpen U){c:ℝ}(hc:c∈U){C:ℝ≥0∞}(f:SchwartzMap ℝ ℂ)
    (h:∀ᵐx∂volume.restrict U,actualEndpointMaximal α s γ 0 0 f x≤C):
    ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 1 c f‖≤C:=by
  let F:=fun x=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 1 x f‖
  have hF:Continuous F:=ENNReal.continuous_ofReal.comp
    (((actualEndpoint_multiplier_continuous hα hs γ 0 0 f).comp (continuous_const.prodMk continuous_id)).norm)
  have h':∀ᵐ x∂volume.restrict U,F x≤C:=h.mono fun x hx=>
    (actualEndpoint_maximal_norm_le hα hs (t:=1) (by norm_num) γ 0 0 x f).trans hx
  change F c≤C
  by_contra! H
  let V:=U∩{x|C<F x}
  have hV:IsOpen V:=hU.inter (isOpen_lt continuous_const hF)
  have hVc:c∈V:=⟨hc,H⟩
  have hVpos:0<(volume:Measure ℝ) V:=hV.measure_pos volume ⟨c,hVc⟩
  have hVzero:(volume.restrict U) V=0:=by
    have H' : ∀ᵐx∂volume.restrict U,x∉V:=h'.mono fun x hx hv=>not_lt_of_ge hx hv.2
    simpa using ae_iff.mp H'
  rw [Measure.restrict_apply hV.measurableSet,inter_eq_left.2 inter_subset_left] at hVzero
  exact hVpos.ne' hVzero

theorem actualBlowupNorm_infty_lower {α s γ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    {U:Set ℝ}(hU:IsOpen U)(c:ℝ)(hc:c∈U){D:ℝ→ℝ}(hD:Integrable D)(hDp:∀x,0≤D x)
    (hTrunc:∀r:ℝ,r≠0→∀M≥1,‖actualSmoothTruncatedKernel actualEndpointCutoff 4 M α s γ 0 0 1 r‖≤D r)
    (hK:Integrable (actualFractionalKernel α s γ 0 0 1)):
    ENNReal.ofReal (∫x,‖actualFractionalKernel α s γ 0 0 1 x‖)≤actualBlowupNorm α s γ U true:=by
  unfold actualBlowupNorm
  simp only [ite_true]
  apply le_sInf
  intro C hC
  let F:=fun n:ℕ=>actualBlowupPhaseSchwartz hα s γ c n
  let K:=actualFractionalKernel α s γ 0 0 1
  have hNorm(n:ℕ):eLpNorm (F n) ∞ volume≤1:=by
    rw [eLpNorm_exponent_top (F n).continuous.aestronglyMeasurable]
    exact (eLpNormEssSup_le_of_ae_bound (ae_of_all _ (actualBlowupPhaseSchwartz_bound hα s γ c n))).trans_eq ENNReal.ofReal_one
  have hPt(n:ℕ):ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 1 c (F n)‖≤C:=
    actualBlowup_continuous_time_one_bound hα hs hU hc (F n) ((hC (F n)).mono fun x hx=>
      hx.trans ((mul_le_mul' le_rfl (hNorm n)).trans_eq (mul_one _)))
  have hConv(n:ℕ):actualEndpointMultiplier α s γ 0 0 1 c (F n)=∫y,K (c-y)*F n y:=
    actualEndpoint_convolution hα hα1 hs (t:=1) (by norm_num) γ 0 0 c (F n) hD hDp hTrunc
  have H:=actualBlowup_phase_integral_limit (c:=c) hα hα1 hs hK
  have H':Tendsto (fun n:ℕ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ 0 0 1 c (F n)‖) atTop
      (𝓝 (ENNReal.ofReal (∫y,‖K (c-y)‖))):=by
    have H'' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H.norm
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))] at H''
    apply H''.congr
    intro n
    rw [hConv]
    rfl
  have hEnd:=le_of_tendsto H' (Eventually.of_forall hPt)
  rw [integral_sub_left_eq_self (fun y=>‖K y‖) volume c] at hEnd
  exact hEnd

end
end R532
