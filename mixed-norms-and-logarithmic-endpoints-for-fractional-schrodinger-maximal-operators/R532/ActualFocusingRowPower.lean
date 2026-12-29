module
public import R532.ActualFocusingKernel

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualPowerRow_rpow_bound {r D:ℝ}(hr:0<r)(hr2:r<2)(hD:0<D)
    (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≤ENNReal.ofReal (2*D))(x:ℝ):
    (∫⁻y in E,ENNReal.ofReal (actualPowerRow x y^r))≤
      ENNReal.ofReal ((2+2/(2/r-1))*D^(1-r/2)):=by
  let μ:=volume.restrict E
  let d:=fun t:ℝ=>μ {y|t<actualPowerRow x y^r}
  let b:=D^(-r/2)
  have hb:0<b:=Real.rpow_pos_of_pos hD _
  have hD₁(t:ℝ):d t≤ENNReal.ofReal (2*D):=(measure_mono (subset_univ _)).trans (by simpa [μ] using hVol)
  have hD₂(t:ℝ)(ht:0<t):d t≤ENNReal.ofReal (2*t^(-2/r)):=by
    have he:{y|t<actualPowerRow x y^r}={y|t^(1/r)<actualPowerRow x y}:=by
      ext y
      change (t<actualPowerRow x y^r)↔(t^(1/r)<actualPowerRow x y)
      rw [one_div,←Real.rpow_lt_rpow_iff (Real.rpow_nonneg ht.le _) (actualPowerRow_nonneg x y) hr,
        Real.rpow_inv_rpow ht.le hr.ne']
    unfold d;rw [he]
    refine ((Measure.restrict_le_self (s:=E) (μ:=volume) _).trans (actualPowerRow_tail x (Real.rpow_pos_of_pos ht _))).trans_eq ?_
    rw [←Real.rpow_mul ht.le,show (1/r)*(-2)=-2/r by ring]
  have hEq:(∫⁻y in E,ENNReal.ofReal (actualPowerRow x y^r))=∫⁻t in Ioi 0,d t:=
    lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun y=>Real.rpow_nonneg (actualPowerRow_nonneg x y) _)
      ((actualPowerRow_measurable x).pow_const r).aemeasurable
  have hSplit:Ioi (0:ℝ)=Ioc 0 b∪Ioi b:=by
    ext t;simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro ht;by_cases h:t≤b
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h,_⟩|h);exact h;exact hb.trans h
  have hDisj:Disjoint (Ioc (0:ℝ) b) (Ioi b):=Set.disjoint_left.mpr fun t ht ht'=>not_lt_of_ge ht.2 ht'
  have hLow:(∫⁻t in Ioc (0:ℝ) b,d t)≤ENNReal.ofReal (2*D*b):=by
    calc
      _≤∫⁻_t in Ioc (0:ℝ) b,ENNReal.ofReal (2*D):=lintegral_mono hD₁
      _=_:=by rw [setLIntegral_const,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul (by positivity)]
  have hpow:-2/r< -1:=by apply (div_lt_iff₀ hr).2;linarith
  have hHigh:(∫⁻t in Ioi b,d t)≤ENNReal.ofReal (2/(2/r-1)*b^(1-2/r)):=by
    have hI:IntegrableOn (fun t:ℝ=>2*t^(-2/r)) (Ioi b):=
      (integrableOn_Ioi_rpow_of_lt hpow hb).const_mul 2
    have hNN:∀ᵐ t ∂volume.restrict (Ioi b),0≤2*t^(-2/r):=by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (hb.trans ht).le _)
    calc
      _≤∫⁻t in Ioi b,ENNReal.ofReal (2*t^(-2/r)):=setLIntegral_mono' measurableSet_Ioi (fun t ht=>hD₂ t (hb.trans ht))
      _=ENNReal.ofReal (∫t in Ioi b,2*t^(-2/r)):=(ofReal_integral_eq_lintegral_ofReal hI hNN).symm
      _=_:=by
        rw [integral_const_mul,integral_Ioi_rpow_of_lt hpow hb]
        congr 1
        rw [show -2/r+1=1-2/r by ring]
        field_simp [hr.ne',show r-2≠0 by linarith,show 2-r≠0 by linarith,show -2+r≠0 by linarith,show 2/r-1≠0 by have H:1<2/r:=(lt_div_iff₀ hr).2 (by linarith);linarith]
        ring
  rw [hEq,hSplit,lintegral_union measurableSet_Ioi hDisj]
  refine (add_le_add hLow hHigh).trans_eq ?_
  have hP:0<2/r-1:=sub_pos.mpr ((lt_div_iff₀ hr).2 (by linarith))
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hDb:D*b=D^(1-r/2):=by
    unfold b
    conv_lhs=>enter[1];rw [←Real.rpow_one D]
    rw [←Real.rpow_add hD]
    congr 1;ring
  have hB:b^(1-2/r)=D^(1-r/2):=by
    unfold b
    rw [←Real.rpow_mul hD.le]
    congr 1;field_simp [hr.ne'];ring
  rw [mul_assoc,hDb,hB]
  ring

theorem actualFocusingKernel_unit_power {α r:ℝ}(hα:0<α)(hα1:α<1)(hr:1≤r)(hr2:r<2):
    ∃J:ℝ≥0∞,J≠⊤∧∀R≥1,∀t:ℝ,|t|≤R→
      (∫⁻z,‖actualFocusingKernel zero_lt_one α t z‖ₑ^r)≤J*ENNReal.ofReal (R^(1-r/2)):=by
  obtain ⟨c,C,M,hc,hC,hM,H⟩:=actualFractionalTTstar_envelope hα hα1 actualCrossingOuterCutoff
    actualCrossingOuterCutoff_smooth actualCrossingOuterCutoff_support
  let A:=ENNReal.ofReal ((2+2/(2/r-1))*(c⁻¹)^(1-r/2))
  let J:ℝ≥0∞:=(ENNReal.ofReal M)^r*(2:ℝ≥0∞)^(r-1)*(A+4)
  have hr0:0<r:=zero_lt_one.trans_le hr
  refine ⟨J,ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,by norm_num⟩),?_⟩
  intro R hR t ht
  have hR0:0<R:=zero_lt_one.trans_le hR
  let T:ℝ→ℝ:=fun z=>if z=0 then 0 else t
  let E:Set ℝ:=Icc (-R/c) (R/c)
  let P:ℝ→ℝ≥0∞:=fun z=>E.indicator (fun z=>ENNReal.ofReal (actualPowerRow 0 z)) z
  let Q:ℝ→ℝ≥0∞:=fun z=>ENNReal.ofReal (actualRemainderRow 1 1 0 z)
  have hPmeas:Measurable P:=(actualPowerRow_measurable 0).ennreal_ofReal.indicator measurableSet_Icc
  have hQmeas:Measurable Q:=(actualRemainderRow_measurable 1 1 0).ennreal_ofReal
  have hB:∀ᵐ z ∂(volume:Measure ℝ),‖actualFocusingKernel zero_lt_one α t z‖ₑ≤ENNReal.ofReal M*(P z+Q z):=by
    filter_upwards [volume.ae_ne (0:ℝ)] with z hz
    have hEq:actualFocusingKernel zero_lt_one α t z=actualFractionalTTstarKernel α 1 actualCrossingOuterCutoff T z 0:=by
      rw [actualFocusingKernel_integral]
      unfold actualFractionalTTstarKernel T
      simp [hz]
    rw [hEq,←ofReal_norm]
    have HK:=H 1 zero_lt_one T z 0 hz
    simp only [Real.one_rpow] at HK
    have hK:actualQuadraticEnvelope T 1 c C 1 1 z 0≤(E.indicator (actualPowerRow 0) z)+actualRemainderRow 1 1 0 z:=by
      unfold actualQuadraticEnvelope
      have hs:(actualStationarySet T 1 c C z).indicator (actualPowerRow z) 0≤E.indicator (actualPowerRow 0) z:=by
        by_cases h:0∈actualStationarySet T 1 c C z
        · have h' : c*|z|≤R:=by
            have H':c*1*|0-z|≤|T 0-T z|:=h.1
            simp [T,hz,abs_sub_comm] at H'
            exact H'.trans ht
          obtain ⟨ha,hb⟩:=abs_le.mp (show |z|≤R/c from (le_div_iff₀ hc).2 (by simpa only [mul_comm] using h'))
          have hE':z∈E:=⟨by simpa [neg_div] using ha,hb⟩
          rw [indicator_of_mem h,indicator_of_mem hE',actualPowerRow,actualPowerRow,abs_sub_comm]
        · rw [indicator_of_notMem h]
          exact indicator_nonneg (fun z _=>actualPowerRow_nonneg 0 z) _
      exact add_le_add hs (by unfold actualRemainderRow;rw [abs_sub_comm])
    refine (ENNReal.ofReal_le_ofReal (HK.trans (mul_le_mul_of_nonneg_left hK hM))).trans_eq ?_
    rw [ENNReal.ofReal_mul hM,ENNReal.ofReal_add (indicator_nonneg (fun z _=>actualPowerRow_nonneg 0 z) _) (actualRemainderRow_nonneg zero_lt_one)]
    congr 1
    congr 1
    unfold P;by_cases hzE:z∈E <;> simp [hzE]
  have hEvol:volume E≤ENNReal.ofReal (2*(R/c)):=by unfold E;rw [Real.volume_Icc];apply ENNReal.ofReal_le_ofReal;ring_nf;exact le_rfl
  have hPA:(∫⁻z,(P z)^r)≤A*ENNReal.ofReal (R^(1-r/2)):=by
    have he:(fun z=>(P z)^r)=E.indicator (fun z=>ENNReal.ofReal (actualPowerRow 0 z^r)):=by
      funext z;unfold P;by_cases h:z∈E
      · rw [indicator_of_mem h,indicator_of_mem h,ENNReal.ofReal_rpow_of_nonneg (actualPowerRow_nonneg 0 z) hr0.le]
      · rw [indicator_of_notMem h,indicator_of_notMem h,ENNReal.zero_rpow_of_pos hr0]
    rw [he,lintegral_indicator measurableSet_Icc]
    refine (actualPowerRow_rpow_bound hr0 hr2 (div_pos hR0 hc) E measurableSet_Icc hEvol 0).trans_eq ?_
    unfold A
    have hcR:(R/c)^(1-r/2)=R^(1-r/2)*(c⁻¹)^(1-r/2):=by rw [div_eq_mul_inv,Real.mul_rpow hR0.le (inv_nonneg.mpr hc.le)]
    have hGap:0<2/r-1:=sub_pos.mpr ((lt_div_iff₀ hr0).2 (by linarith))
    rw [hcR,←ENNReal.ofReal_mul (by positivity)]
    congr 1;ring
  have hQB:(∫⁻z,(Q z)^r)≤4:=by
    have hle(z:ℝ):Q z≤1:=by
      unfold Q
      refine (ENNReal.ofReal_le_ofReal (actualRemainderRow_le zero_lt_one zero_lt_one)).trans_eq ?_
      norm_num
    refine (lintegral_mono (g:=Q) fun z=>?_).trans ?_
    · simpa only [ENNReal.rpow_one] using (ENNReal.rpow_le_rpow_of_exponent_ge (hle z) hr)
    · unfold Q
      refine (actualRemainderRow_full_bound zero_lt_one zero_lt_one 0).trans_eq ?_
      norm_num
  have hRpow:1≤ENNReal.ofReal (R^(1-r/2)):=ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hR (by linarith))
  calc
    _≤∫⁻z,(ENNReal.ofReal M)^r*(2:ℝ≥0∞)^(r-1)*((P z)^r+(Q z)^r):=by
      apply lintegral_mono_ae
      filter_upwards [hB] with z hz
      refine (ENNReal.rpow_le_rpow hz hr0.le).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,mul_assoc]
      exact mul_le_mul_right (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hr) _
    _=(ENNReal.ofReal M)^r*(2:ℝ≥0∞)^(r-1)*((∫⁻z,(P z)^r)+(∫⁻z,(Q z)^r)):=by
      change (∫⁻z,(ENNReal.ofReal M)^r*2^(r-1)*(((fun z=>P z^r)+(fun z=>Q z^r)) z))=_
      rw [lintegral_const_mul _ ((hPmeas.pow_const r).add (hQmeas.pow_const r))]
      simp only [Pi.add_apply]
      rw [lintegral_add_left (hPmeas.pow_const r)]
    _≤J*ENNReal.ofReal (R^(1-r/2)):=by
      unfold J
      rw [mul_assoc (ENNReal.ofReal M^r*(2:ℝ≥0∞)^(r-1)),add_mul]
      exact mul_le_mul_right (add_le_add hPA (hQB.trans (le_mul_of_one_le_right' hRpow))) _

end
end R532
