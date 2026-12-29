module
public import R532.ActualKernelFarLowBounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- The low-frequency cosine cancellation is genuine integration by parts
at the fractional singularity: after one integration the derivative is
locally integrable at zero, and the second one is only on [1/r,4]. -/
theorem actualFarCosine_bound {α M r:ℝ}(hα:0<α)(hα1:α<1)(hM:0<M)
    (hr:1≤r)(g d dd:ℝ→ℂ)(hg:Continuous g)
    (hd:∀x>0,HasDerivAt g (d x) x)
    (hdd:∀x>0,HasDerivAt d (dd x) x)
    (hc:∀a>0,ContinuousOn dd (Icc a 4))
    (hB:∀x>0,x≤4→‖d x‖≤M*x^(α-1)∧‖dd x‖≤M*x^(α-2))
    (hg4:g 4=0)(hd4:d 4=0):
    ‖∫x in (0:ℝ)..4,g x*(Real.cos (r*x):ℂ)‖≤
      M*(1/α+1+1/(1-α))*r^(-1-α):=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let a:=r⁻¹
  have ha:0<a:=inv_pos.mpr hr0
  have ha4:a≤4:=(inv_le_one_of_one_le₀ hr).trans (by norm_num)
  have hDint (b:ℝ)(hb:0≤b)(hb4:b≤4):IntervalIntegrable d volume 0 b:=by
    have hP:=intervalIntegral.intervalIntegrable_rpow' (r:=α-1) (a:=0) (b:=b) (by linarith : -1<α-1)
    have hDC:ContinuousOn d (Ioc 0 b):=fun x hx=>(hdd x hx.1).continuousAt.continuousWithinAt
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact (hP.1.const_mul M).mono' (hDC.aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
          exact (hB x hx.1 (hx.2.trans hb4)).1)
  let c:ℝ→ℂ:=fun x=>(Real.cos (r*x):ℂ)
  let s:ℝ→ℂ:=fun x=>(Real.sin (r*x):ℂ)
  let v:ℝ→ℂ:=fun x=>s x/(r:ℂ)
  let w:ℝ→ℂ:=fun x=>-c x/(r:ℂ)
  have hC:Continuous c:=Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hS:Continuous s:=Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hV:Continuous v:=hS.div_const _
  have hW:Continuous w:=hC.neg.div_const _
  have hCos (x:ℝ):‖c x‖≤1:=by simp only [c,Complex.norm_real,Real.norm_eq_abs];exact Real.abs_cos_le_one _
  have hSin (x:ℝ):‖s x‖≤1:=by simp only [s,Complex.norm_real,Real.norm_eq_abs];exact Real.abs_sin_le_one _
  have hDV (x:ℝ):HasDerivAt v (c x) x:=by
    have H:=((Real.hasDerivAt_sin (r*x)).comp x ((hasDerivAt_id x).const_mul r)).ofReal_comp.div_const (r:ℂ)
    convert H using 1
    · funext y;rfl
    · change (Real.cos (r*x):ℂ)=_
      push_cast
      field_simp
  have hDW (x:ℝ):HasDerivAt w (s x) x:=by
    have H:=((Real.hasDerivAt_cos (r*x)).comp x ((hasDerivAt_id x).const_mul r)).ofReal_comp.neg.div_const (r:ℂ)
    convert H using 1
    · funext y;rfl
    · change (Real.sin (r*x):ℂ)=_
      push_cast
      field_simp
  have hI:∫x in (0:ℝ)..4,g x*c x=g 4*v 4-g 0*v 0-∫x in (0:ℝ)..4,d x*v x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg.continuousOn hV.continuousOn
    · intro x hx;exact hd x (by simpa using hx.1)
    · exact fun x _=>hDV x
    · exact hDint 4 (by norm_num) le_rfl
    · exact hC.intervalIntegrable _ _
  have hV0:v 0=0:=by simp [v,s]
  rw [hg4,zero_mul,hV0,mul_zero,sub_zero,zero_sub] at hI
  have hDc:ContinuousOn d (Icc a 4):=fun x hx=>(hdd x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hDD:=hc a ha
  have hI2:∫x in a..4,d x*s x=d 4*w 4-d a*w a-∫x in a..4,dd x*w x:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le ha4] using hDc
    · exact hW.continuousOn
    · rw [min_eq_left ha4,max_eq_right ha4];exact fun x hx=>hdd x (ha.trans hx.1)
    · exact fun x _=>hDW x
    · exact hDD.intervalIntegrable_of_Icc ha4
    · exact hS.intervalIntegrable _ _
  rw [hd4,zero_mul,zero_sub] at hI2
  have hC1:‖∫x in (0:ℝ)..a,d x*s x‖≤M/α*a^α:=by
    rw [intervalIntegral.integral_of_le ha.le]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hP:=intervalIntegral.intervalIntegrable_rpow' (r:=α-1) (a:=0) (b:=a) (by linarith : -1<α-1)
    have hL:IntegrableOn (fun x=>d x*s x) (Ioc 0 a):=
      by change Integrable _ (volume.restrict (Ioc 0 a)); simpa only [mul_comm] using (hDint a ha.le ha4).1.bdd_mul hS.measurable.aestronglyMeasurable (ae_of_all _ hSin)
    have H: (∫x in Ioc (0:ℝ) a,‖d x*s x‖)≤∫x in Ioc (0:ℝ) a,M*x^(α-1):=by
      apply integral_mono_ae hL.norm (hP.1.const_mul M)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hSin x)).trans (hB x hx.1 (hx.2.trans ha4)).1
    refine H.trans_eq ?_
    rw [←intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith)),show α-1+1=α by ring,Real.zero_rpow hα.ne',sub_zero]
    ring
  have hWnorm (x:ℝ):‖w x‖≤1/r:=by
    simp only [w,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    exact div_le_div_of_nonneg_right (hCos x) hr0.le
  have hC2:‖∫x in a..4,dd x*w x‖≤M/r/(1-α)*a^(α-1):=by
    refine (intervalIntegral.norm_integral_le_integral_norm ha4).trans ?_
    have hP:=actualRpow_continuousOn_positive (b:=4) ha (α-2)
    have H:(∫x in a..4,‖dd x*w x‖)≤∫x in a..4,(M/r)*x^(α-2):=by
      apply intervalIntegral.integral_mono_on ha4
        ((hDD.mul hW.continuousOn).norm.intervalIntegrable_of_Icc ha4)
        ((continuousOn_const.mul hP).intervalIntegrable_of_Icc ha4)
      intro x hx
      change ‖dd x*w x‖≤(M/r)*x^(α-2)
      rw [norm_mul]
      calc
        _≤(M*x^(α-2))*(1/r):=mul_le_mul (hB x (ha.trans_le hx.1) hx.2).2 (hWnorm x) (norm_nonneg _) (mul_nonneg hM.le (Real.rpow_nonneg (ha.trans_le hx.1).le _))
        _=_:=by ring
    refine H.trans ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le ha4];exact fun h=>not_le_of_gt ha h.1⟩),
      show α-2+1=α-1 by ring]
    have HP:0≤(4:ℝ)^(α-1):=Real.rpow_nonneg (by norm_num) _
    have hh:0<1-α:=sub_pos.mpr hα1
    rw [show α-1= -(1-α) by ring,div_neg_eq_neg_div]
    have H':-( (4:ℝ)^(-(1-α))-a^(-(1-α))) / (1-α) ≤ a^(-(1-α))/(1-α):=
      div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) (-(1-α))]) hh.le
    calc
      _≤(M/r)*(a^(-(1-α))/(1-α)):=mul_le_mul_of_nonneg_left (by simpa only [neg_div] using H') (by positivity)
      _=_:=by ring
  have hC3:‖∫x in a..4,d x*s x‖≤M/r*a^(α-1)+M/r/(1-α)*a^(α-1):=by
    rw [hI2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg,norm_mul]
    refine add_le_add ?_ hC2
    calc
      _≤(M*a^(α-1))*(1/r):=mul_le_mul (hB a ha ha4).1 (hWnorm a) (norm_nonneg _) (by positivity)
      _=_:=by ring
  have hDsi (b c:ℝ)(hI:IntervalIntegrable d volume b c):IntervalIntegrable (fun x=>d x*s x) volume b c:=
    ⟨by change Integrable _ (volume.restrict (Ioc b c));simpa only [mul_comm] using hI.1.bdd_mul hS.measurable.aestronglyMeasurable (ae_of_all _ hSin),
      by change Integrable _ (volume.restrict (Ioc c b));simpa only [mul_comm] using hI.2.bdd_mul hS.measurable.aestronglyMeasurable (ae_of_all _ hSin)⟩
  have H1:=hDsi 0 a (hDint a ha.le ha4)
  have H2:=hDsi a 4 (hDc.intervalIntegrable_of_Icc ha4)
  change ‖∫x in (0:ℝ)..4,g x*c x‖≤_
  rw [hI,norm_neg]
  have hVeq:(∫x in (0:ℝ)..4,d x*v x)= (∫x in (0:ℝ)..4,d x*s x)/(r:ℂ):=by
    rw [←intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp[v]
    ring
  rw [hVeq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0,
    ←intervalIntegral.integral_add_adjacent_intervals H1 H2]
  refine (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hC1 hC3)) hr0.le).trans_eq ?_
  have haP (p:ℝ):a^p=r^(-p):=by
    dsimp[a];rw [←Real.rpow_neg_one,←Real.rpow_mul hr0.le];congr 1;ring
  rw [haP,haP]
  have he1:r^(-1-α)=r^(-α)/r:=by rw [show -1-α= -α-1 by ring,Real.rpow_sub hr0,Real.rpow_one]
  have he2:r^(-(α-1))=r^(-α)*r:=by rw [show -(α-1)= -α+1 by ring,Real.rpow_add hr0,Real.rpow_one]
  rw [he1,he2]
  field_simp <;> ring

theorem actualFarLowWaveDD_continuousOn (α s γ κ τ t:ℝ){a b:ℝ}(ha:0<a):
    ContinuousOn (actualFarLowWaveDD α s γ κ τ t) (Icc a b):=by
  unfold actualFarLowWaveDD
  have hw:= (actualFarLow_smooth s γ κ τ).continuous.continuousOn (s:=Icc a b)
  have hd:ContinuousOn (deriv (actualFarLow s γ κ τ)) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (actualFarLow_smooth s γ κ τ)).2.continuous.continuousOn
  have hdd:ContinuousOn (deriv (deriv (actualFarLow s γ κ τ))) (Icc a b):=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (actualFarLow_smooth s γ κ τ)).2).2.continuous.continuousOn
  have hp (p:ℝ):ContinuousOn (fun x:ℝ=>x^p) (Icc a b):=actualRpow_continuousOn_positive ha p
  exact (((Complex.continuous_ofReal.comp_continuousOn hdd).add
    ((Complex.continuous_ofReal.comp_continuousOn
      (((continuousOn_const.mul (hp (α-1))).mul hd).add ((continuousOn_const.mul (hp (α-2))).mul hw))).mul continuousOn_const)).sub
    (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.mul (hp (α-1))).pow 2).mul hw))).mul
      (actualPhaseExp_continuousOn (continuousOn_const.mul (hp α)))

theorem actualFarLow_cosine {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀t:ℝ,|t| ≤ 1→∀r≥1,
      ‖∫x in (0:ℝ)..4,actualFarLowWave α s γ κ τ t x*(Real.cos (r*x):ℂ)‖≤C*r^(-1-α):=by
  obtain ⟨M,hM,hB⟩:=actualFarLowWave_derivative_bounds hα hα1 s γ κ τ
  refine ⟨M*(1/α+1+1/(1-α)),by positivity,fun t ht r hr=>?_⟩
  have hz:=actualFarLowWave_zero_jet α s γ κ τ t
  exact actualFarCosine_bound hα hα1 hM hr _ _ _
    (actualFarLowWave_continuous hα s γ κ τ t)
    (fun x hx=>actualFarLowWave_hasDeriv α s γ κ τ t hx)
    (fun x hx=>actualFarLowWaveD_hasDeriv α s γ κ τ t hx)
    (fun a ha=>actualFarLowWaveDD_continuousOn α s γ κ τ t ha)
    (hB t ht) hz.1 hz.2

end
end R532
