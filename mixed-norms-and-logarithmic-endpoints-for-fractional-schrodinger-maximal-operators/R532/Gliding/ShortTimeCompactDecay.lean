module
public import R532.Gliding.ShortTimeHighRay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

/-- True compact oscillatory low frequency bound, allowing an integrable
normalized singular power at 0. Two integrations only on [1/r,4]. -/
theorem shortCompactWave_decay {β M r:ℝ}(hβ: -1<β)(hβ₁:β<1)(hM:0<M)(hr:1≤ |r|)
    (g d dd:ℝ→ℂ)(hg:Continuous g)(hd:∀z>0,HasDerivAt g (d z) z)
    (hdd:∀z>0,HasDerivAt d (dd z) z)(hc:∀a>0,ContinuousOn dd (Icc a 4))
    (hB:∀z>0,z≤4→‖g z‖≤M*z^β ∧ ‖d z‖≤M*z^(β-1) ∧ ‖dd z‖≤M*z^(β-2))
    (hg4:g 4=0)(hd4:d 4=0):
    ‖∫z in (0:ℝ)..4,g z*actualPhaseExp (fun z=>r*z) z‖≤
      M*(1/(β+1)+2+1/(1-β))*|r| ^(-1-β):=by
  let a:=|r|⁻¹
  have hr₀:0< |r|:=zero_lt_one.trans_le hr
  have hn:r≠0:=abs_pos.mp hr₀
  have ha:0<a:=inv_pos.mpr hr₀
  have ha4:a≤4:=(inv_le_one_of_one_le₀ hr).trans (by norm_num)
  let P:=actualPhaseExp (fun z:ℝ=>r*z)
  let V:=fun z=>P z/((r:ℂ)*Complex.I)
  let W:=fun z=>V z/((r:ℂ)*Complex.I)
  have hP:Continuous P:=by unfold P actualPhaseExp;fun_prop
  have hV:Continuous V:=hP.div_const _
  have hW:Continuous W:=hV.div_const _
  have hPN:∀z,‖P z‖=1:=actualPhaseExp_norm _
  have hVN:∀z,‖V z‖=1/ |r|:=by
    intro z;unfold V;rw [norm_div,hPN,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  have hWN:∀z,‖W z‖=1/ |r| ^2:=by
    intro z;unfold W;rw [norm_div,hVN,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one];ring
  have hD:∀z,HasDerivAt V (P z) z:=by
    intro z
    have H:HasDerivAt P (((r:ℂ)*Complex.I)*P z) z:=actualPhaseExp_hasDeriv (by simpa using (hasDerivAt_id z).const_mul r)
    have H':HasDerivAt V ((((r:ℂ)*Complex.I)*P z)/((r:ℂ)*Complex.I)) z:=H.div_const _
    convert H' using 1
    field_simp [Complex.ofReal_ne_zero.mpr hn,Complex.I_ne_zero]
  have hWD:∀z,HasDerivAt W (V z) z:=by
    intro z
    have H:HasDerivAt W (P z/((r:ℂ)*Complex.I)) z:=(hD z).div_const _
    exact H
  have hDc:ContinuousOn d (Icc a 4):=fun z hz=>(hdd z (ha.trans_le hz.1)).continuousAt.continuousWithinAt
  have hDD:=hc a ha
  have hLow:‖∫z in (0:ℝ)..a,g z*P z‖≤M/(β+1)*a^(β+1):=by
    refine (intervalIntegral.norm_integral_le_integral_norm ha.le).trans ?_
    have hI:=intervalIntegral.intervalIntegrable_rpow' (r:=β) (a:=0) (b:=a) hβ
    rw [intervalIntegral.integral_of_le ha.le]
    have H:(∫z in Ioc (0:ℝ) a,‖g z*P z‖)≤∫z in Ioc (0:ℝ) a,M*z^β:=by
      apply integral_mono_ae ((hg.mul hP).norm.intervalIntegrable _ _).1 (hI.1.const_mul M)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
      change ‖g z*P z‖≤M*z^β
      rw [norm_mul,hPN,mul_one]
      exact (hB z hz.1 (hz.2.trans ha4)).1
    refine H.trans_eq ?_
    rw [← intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_const_mul,integral_rpow (Or.inl hβ),Real.zero_rpow (by linarith : β+1≠0),sub_zero]
    ring
  have hIBP1:∫z in a..4,g z*P z=g 4*V 4-g a*V a-∫z in a..4,d z*V z:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg.continuousOn hV.continuousOn
    · rw [min_eq_left ha4,max_eq_right ha4];exact fun z hz=>hd z (ha.trans hz.1)
    · exact fun z _=>hD z
    · exact hDc.intervalIntegrable_of_Icc ha4
    · exact hP.intervalIntegrable _ _
  have hIBP2:∫z in a..4,d z*V z=d 4*W 4-d a*W a-∫z in a..4,dd z*W z:=by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le ha4] using hDc
    · exact hW.continuousOn
    · rw [min_eq_left ha4,max_eq_right ha4];exact fun z hz=>hdd z (ha.trans hz.1)
    · exact fun z _=>hWD z
    · exact hDD.intervalIntegrable_of_Icc ha4
    · exact hV.intervalIntegrable _ _
  have hInt:‖∫z in a..4,dd z*W z‖≤M/ |r| ^2/(1-β)*a^(β-1):=by
    refine (intervalIntegral.norm_integral_le_integral_norm ha4).trans ?_
    have hPwr:=actualRpow_continuousOn_positive (b:=4) ha (β-2)
    have H: (∫z in a..4,‖dd z*W z‖)≤∫z in a..4,(M/ |r| ^2)*z^(β-2):=by
      apply intervalIntegral.integral_mono_on ha4 ((hDD.mul hW.continuousOn).norm.intervalIntegrable_of_Icc ha4)
        ((continuousOn_const.mul hPwr).intervalIntegrable_of_Icc ha4)
      intro z hz
      change ‖dd z*W z‖≤(M/|r|^2)*z^(β-2)
      rw [norm_mul,hWN]
      exact (mul_le_mul_of_nonneg_right (hB z (ha.trans_le hz.1) hz.2).2.2 (by positivity)).trans_eq (by ring)
    refine H.trans ?_
    rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le ha4];exact fun h=>not_le_of_gt ha h.1⟩),
      show β-2+1=β-1 by ring,show β-1= -(1-β) by ring,div_neg_eq_neg_div]
    have H':-((4:ℝ)^(-(1-β))-a^(-(1-β)))/(1-β)≤a^(-(1-β))/(1-β):=
      div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (by norm_num:(0:ℝ)≤4) (-(1-β))]) (by linarith)
    rw [←neg_div]
    exact (mul_le_mul_of_nonneg_left H' (show 0≤M/|r|^2 by positivity)).trans_eq (by ring)
  have hA:‖g a*V a‖≤M*a^β/ |r|:=by
    rw [norm_mul,hVN]
    exact (mul_le_mul_of_nonneg_right (hB a ha ha4).1 (by positivity)).trans_eq (by ring)
  have hD':‖d a*W a‖≤M*a^(β-1)/ |r| ^2:=by
    rw [norm_mul,hWN]
    exact (mul_le_mul_of_nonneg_right (hB a ha ha4).2.1 (by positivity)).trans_eq (by ring)
  have hHigh:‖∫z in a..4,g z*P z‖≤M*a^β/ |r|+M*a^(β-1)/ |r| ^2+M/ |r| ^2/(1-β)*a^(β-1):=by
    rw [hIBP1,hIBP2,hg4,hd4,zero_mul,zero_mul,zero_sub,zero_sub]
    exact (norm_sub_le _ _).trans (by
      rw [norm_neg]
      have H:‖-(d a*W a)-∫z in a..4,dd z*W z‖≤M*a^(β-1)/|r|^2+M/|r|^2/(1-β)*a^(β-1):=by
        exact (norm_sub_le _ _).trans (by rw [norm_neg];exact add_le_add hD' hInt)
      exact (add_le_add hA H).trans_eq (by ring))
  change ‖∫z in (0:ℝ)..4,g z*P z‖≤_
  have hSplit:(∫z in 0..a,g z*P z)+(∫z in a..4,g z*P z)=∫z in (0:ℝ)..4,g z*P z:=intervalIntegral.integral_add_adjacent_intervals ((hg.mul hP).intervalIntegrable _ _) ((hg.mul hP).intervalIntegrable _ _)
  rw [←hSplit]
  refine (norm_add_le _ _).trans ((add_le_add hLow hHigh).trans_eq ?_)
  have hPow(p:ℝ):a^p=|r| ^(-p):=by unfold a;rw [Real.inv_rpow hr₀.le,Real.rpow_neg hr₀.le]
  rw [hPow,hPow,hPow]
  have hP1:|r| ^(-β)=|r| ^(-1-β)*|r|:=by
    calc
      _=|r| ^((-1-β)+(1:ℝ)):=by congr 1;ring
      _=_:=by rw [Real.rpow_add hr₀,Real.rpow_one]
  have hP2:|r| ^(-(β-1))=|r| ^(-1-β)*|r| ^2:=by
    rw [← Real.rpow_natCast,← Real.rpow_add hr₀];congr 1;norm_num;ring
  rw [show -(β+1)= -1-β by ring,hP1,hP2]
  field_simp [hr₀.ne'];ring

end
end R532
