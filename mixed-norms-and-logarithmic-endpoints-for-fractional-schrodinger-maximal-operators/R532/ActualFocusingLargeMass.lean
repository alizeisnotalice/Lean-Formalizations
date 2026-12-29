module
public import R532.ActualFocusingNormalizedConvolution
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFocusing_high_mass (f:LineL2){p a:ℝ}(hp:3<p)(ha:0<a)
    (hf:MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)):
    MemLp (amplitudeHigh f a:ℝ→ℂ) (ENNReal.ofReal 3) ∧
    physicalPMass 3 (amplitudeHigh f a)≤a^(3-p)*physicalPMass p f:=by
  have hp0:0<p:=by linarith
  have hF:Integrable (fun y=>‖f y‖^p):=by
    simpa [ENNReal.toReal_ofReal hp0.le,memLp_one_iff_integrable] using hf.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hP:0≤a^(3-p):=Real.rpow_nonneg ha.le _
  have hbound:∀ᵐ y∂volume,‖amplitudeHigh f a y‖^(3:ℝ)≤a^(3-p)*‖f y‖^p:=by
    filter_upwards [amplitudeHigh_ae f a] with y hy
    rw [hy]
    by_cases h:a<‖f y‖
    · rw [indicator_of_mem (show y∈amplitudeHighSet f a from h)]
      calc
        _=‖f y‖^(3-p)*‖f y‖^p:=by rw [←Real.rpow_add (ha.trans h),show 3-p+p=3 by ring]
        _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ha h.le (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [indicator_of_notMem (show y∉amplitudeHighSet f a from h),norm_zero,Real.zero_rpow (by norm_num)]
      positivity
  have hI:Integrable (fun y=>‖amplitudeHigh f a y‖^(3:ℝ)):=by
    apply (hF.const_mul (a^(3-p))).mono'
      (((Lp.stronglyMeasurable (amplitudeHigh f a)).measurable.norm.pow_const (3:ℝ)).aestronglyMeasurable)
    filter_upwards [hbound] with y hy
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hL:MemLp (amplitudeHigh f a:ℝ→ℂ) (ENNReal.ofReal 3):=by
    apply (integrable_norm_rpow_iff (Lp.stronglyMeasurable (amplitudeHigh f a)).aestronglyMeasurable
      (by norm_num:ENNReal.ofReal 3≠0) ENNReal.ofReal_ne_top).mp
    simpa using hI
  refine ⟨hL,?_⟩
  unfold physicalPMass
  exact (integral_mono_ae hI (hF.const_mul _) hbound).trans_eq (integral_const_mul _ _)

/-- True restricted mass for p>3 comes by splitting the actual L² input
at the optimal height, not by interpolating an unspecified operator. -/
theorem actualFocusing_normalized_large_mass {α p q₀:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hq:3<q₀):
    ∃J≥0,∀E:Set ℝ,MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀R≥1,
      (∀x∈E,|T x|≤R)→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff f x‖)≤
        J*R^(1/2-1/p)*(volume.real E)^(1-3/(p*q₀))*physicalPNorm p f:=by
  obtain ⟨D,hD,HD⟩:=fractional_annular_normalized_mass α 3 q₀ hα hα1
    (Or.inr ⟨rfl,hq⟩) actual_full_annular_broad_law actualFocusingCutoff actualFocusingCutoff_smooth actualFocusingCutoff_band
  obtain ⟨C,hC,HC⟩:=actualFocusing_normalized_inf hα hα1
  refine ⟨C+D,add_nonneg hC.le hD,?_⟩
  intro E hE hEV T hT R hR hTime f hf
  have hp0:0<p:=by linarith
  have hq0:0<q₀:=by linarith
  have hR0:0<R:=zero_lt_one.trans_le hR
  let m:=volume.real E
  let M:=physicalPMass p f
  have hm0:0 ≤ m :=measureReal_nonneg
  have hM0:0≤M:=physicalPMass_nonneg _ _
  by_cases hm:m=0
  · have hV:volume E=0:=by
      have hh:=ENNReal.ofReal_toReal hEV
      change ENNReal.ofReal m=volume E at hh
      rwa [hm,ENNReal.ofReal_zero,eq_comm] at hh
    rw [Measure.restrict_eq_zero.mpr hV,integral_zero_measure]
    exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hC.le hD) (Real.rpow_nonneg hR0.le _)) (Real.rpow_nonneg hm0 _)) (physicalPNorm_nonneg _ _)
  have hm1:0 < m :=lt_of_le_of_ne hm0 (Ne.symm hm)
  have hF:Integrable (fun y=>‖f y‖^p):=by
    simpa [ENNReal.toReal_ofReal hp0.le,memLp_one_iff_integrable] using hf.norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  by_cases hM:M=0
  · have hfz:∀ᵐ y∂volume,f y=0:=by
      have H:∀ᵐ y∂volume,‖f y‖^p=0:=(integral_eq_zero_iff_of_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _) hF).mp hM
      filter_upwards [H] with y hy
      by_contra h
      exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr h) p).ne' hy
    have hZero(x:ℝ):fractionalAnnularEvolution α T actualFocusingCutoff f x=0:=by
      rw [actualFocusing_normalized_convolution]
      exact integral_eq_zero_of_ae (by filter_upwards [hfz] with y hy;rw [hy,mul_zero];rfl)
    simp_rw [hZero,norm_zero,integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hC.le hD) (Real.rpow_nonneg hR0.le _)) (Real.rpow_nonneg hm0 _)) (physicalPNorm_nonneg _ _)
  have hM1:0 < M :=lt_of_le_of_ne hM0 (Ne.symm hM)
  let a:=R^(-1/p)*m^(-3/(p*q₀))*M^(1/p)
  have ha:0<a:=by unfold a;positivity
  let fH:=amplitudeHigh f a
  let fL:=amplitudeLow f a
  obtain ⟨hHF,hHP⟩:=actualFocusing_high_mass f hp ha hf
  have hHI:IntegrableOn (fun x=>‖fractionalAnnularEvolution α T actualFocusingCutoff fH x‖) E:=by
    haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
    obtain ⟨B,hB⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) actualFocusingCutoff_smooth.continuous.continuousOn
    let B':=max B 0
    have hB':0≤B':=le_max_right _ _
    have hχ:∀ξ,‖actualFocusingCutoff ξ‖≤B':=by
      intro ξ;by_cases h:ξ∈Icc (-2:ℝ) 2
      · exact (hB ξ h).trans (le_max_left _ _)
      · rw [fractionalAnnular_band _ actualFocusingCutoff_band ξ h,norm_zero];exact hB'
    let U:=fun k:ℕ=>fractionalCellAmplitude α T actualFocusingCutoff fH k
    apply (integrable_finsetSum (μ:=volume.restrict E) (Finset.range 64)
      (fun k _=>fractionalCell_integrable hEV α T hT actualFocusingCutoff actualFocusingCutoff_smooth.continuous.measurable fH k)).mono'
      (fractionalAnnular_measurable α T hT actualFocusingCutoff actualFocusingCutoff_smooth.continuous.measurable fH).norm.aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact fractionalAnnular_pointwise α T actualFocusingCutoff actualFocusingCutoff_smooth.continuous.measurable B' hB' hχ actualFocusingCutoff_band fH x
  have hLP:∀x∈E,‖fractionalAnnularEvolution α T actualFocusingCutoff fL x‖≤C*R^(1/2:ℝ)*a:=
    fun x hx=>HC R hR T fL a ha.le (amplitudeLow_bound f a ha.le) x (hTime x hx)
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw [Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  have hLI:IntegrableOn (fun x=>‖fractionalAnnularEvolution α T actualFocusingCutoff fL x‖) E:=by
    apply (integrable_const (C*R^(1/2:ℝ)*a)).mono'
      (fractionalAnnular_measurable α T hT actualFocusingCutoff actualFocusingCutoff_smooth.continuous.measurable fL).norm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hE] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hLP x hx
  have hEq(x:ℝ):fractionalAnnularEvolution α T actualFocusingCutoff f x=
      fractionalAnnularEvolution α T actualFocusingCutoff fH x+fractionalAnnularEvolution α T actualFocusingCutoff fL x:=by
    rw [←actualFocusing_normalized_add,amplitudeSplit_add]
  have hI:IntegrableOn (fun x=>‖fractionalAnnularEvolution α T actualFocusingCutoff f x‖) E:=by
    apply (hHI.add hLI).mono'
      (fractionalAnnular_measurable α T hT actualFocusingCutoff actualFocusingCutoff_smooth.continuous.measurable f).norm.aestronglyMeasurable
    exact ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _),hEq];exact norm_add_le _ _
  have hA: (∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff f x‖)≤
    (∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff fH x‖)+(∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff fL x‖):=by
    refine (integral_mono hI (hHI.add hLI) (fun x=>by rw [hEq];exact norm_add_le _ _)).trans_eq ?_
    exact integral_add hHI hLI
  have hLow:(∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff fL x‖)≤C*R^(1/2:ℝ)*a*m:=by
    refine (integral_mono_ae hLI (integrable_const _) (by filter_upwards [ae_restrict_mem hE] with x hx;exact hLP x hx)).trans_eq ?_
    rw [integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply_univ]
    change m*(C*R^(1/2:ℝ)*a)=_
    ring
  have hHigh:(∫x in E,‖fractionalAnnularEvolution α T actualFocusingCutoff fH x‖)≤
      D*R^(1/2-1/3:ℝ)*m^(1-1/q₀)*(a^(3-p)*M)^(1/3:ℝ):=by
    refine (HD E hE hEV T hT R hR hTime fH hHF).trans ?_
    have H:=Real.rpow_le_rpow (physicalPMass_nonneg _ _) hHP (by norm_num:0≤(1/3:ℝ))
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have hLowEq:R^(1/2:ℝ)*a*m=R^(1/2-1/p)*m^(1-3/(p*q₀))*M^(1/p):=by
    unfold a
    rw [show R^(1/2:ℝ)*(R^(-1/p)*m^(-3/(p*q₀))*M^(1/p))*m=
      (R^(1/2:ℝ)*R^(-1/p))*(m^(-3/(p*q₀))*m)*M^(1/p) by ring,
      ←Real.rpow_add hR0]
    have hmE:m^(-3/(p*q₀))*m=m^(1-3/(p*q₀)):=by
      conv_lhs=>arg 2;rw [←Real.rpow_one m]
      rw [←Real.rpow_add hm1,show -3/(p*q₀)+1=1-3/(p*q₀) by ring]
    rw [hmE]
    congr 2 <;> ring
  have hHighEq:R^(1/2-1/3:ℝ)*m^(1-1/q₀)*(a^(3-p)*M)^(1/3:ℝ)=
      R^(1/2-1/p)*m^(1-3/(p*q₀))*M^(1/p):=by
    rw [Real.mul_rpow (Real.rpow_nonneg ha.le _) hM0,←Real.rpow_mul ha.le]
    unfold a
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      ←Real.rpow_mul hR0.le,←Real.rpow_mul hm1.le,←Real.rpow_mul hM0]
    rw [show (3-p)*(1/3:ℝ)=1-p/3 by ring]
    have hRexp:1/2-1/3+(-1/p)*(1-p/3)=1/2-1/p:=by field_simp [hp0.ne'];ring
    have hmexp:1-1/q₀+(-3/(p*q₀))*(1-p/3)=1-3/(p*q₀):=by field_simp [hp0.ne',hq0.ne'];ring
    have hMexp:1/p*(1-p/3)+1/3=1/p:=by field_simp [hp0.ne'];ring
    calc
      _=(R^(1/2-1/3:ℝ)*R^((-1/p)*(1-p/3)))*(m^(1-1/q₀)*m^((-3/(p*q₀))*(1-p/3)))*(M^(1/p*(1-p/3))*M^(1/3:ℝ)):=by ring
      _=_:=by rw [←Real.rpow_add hR0,←Real.rpow_add hm1,←Real.rpow_add hM1,hRexp,hmexp,hMexp]
  refine hA.trans ((add_le_add hHigh hLow).trans_eq ?_)
  rw [show D*R^(1/2-1/3:ℝ)*m^(1-1/q₀)*(a^(3-p)*M)^(1/3:ℝ)=
      D*(R^(1/2-1/3:ℝ)*m^(1-1/q₀)*(a^(3-p)*M)^(1/3:ℝ)) by ring,
    show C*R^(1/2:ℝ)*a*m=C*(R^(1/2:ℝ)*a*m) by ring,hHighEq,hLowEq]
  unfold physicalPNorm
  ring
end
end R532
