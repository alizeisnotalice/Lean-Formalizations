module
public import R532.ActualFractionalCompactBox
public import R532.ActualFractionalUniformTime

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualStarScale_mono_alpha_time {a α t₀ t r:ℝ}(ha:0<a)(hα1:α<1)(haα:a≤α)
    (ht₀:0<t₀)(hTT:t₀≤t)(hr:0<r)(hr1:r≤a*t₀):
    actualStarScale a t₀ r≤actualStarScale α t r:=by
  have hα:0<α:=ha.trans_le haα
  have ha1:a<1:=haα.trans_lt hα1
  have ht:0<t:=ht₀.trans_le hTT
  have hBase:1≤a*t₀/r:=(le_div_iff₀ hr).2 (by simpa using hr1)
  have hB:a*t₀/r≤α*t/r:=div_le_div_of_nonneg_right (mul_le_mul haα hTT ht₀.le hα.le) hr.le
  have hp:(1/(1-a):ℝ)≤1/(1-α):=one_div_le_one_div_of_le (sub_pos.mpr hα1) (by linarith)
  have hN:actualStarFrequency a t₀ r≤actualStarFrequency α t r:=by
    unfold actualStarFrequency
    exact (Real.rpow_le_rpow_of_exponent_le hBase hp).trans
      (Real.rpow_le_rpow (zero_le_one.trans hBase) hB (by positivity))
  have hN1:1≤actualStarFrequency a t₀ r:=Real.one_le_rpow hBase (one_div_nonneg.mpr (sub_nonneg.mpr ha1.le))
  unfold actualStarScale
  apply Real.sqrt_le_sqrt
  exact mul_le_mul hTT ((Real.rpow_le_rpow_of_exponent_le hN1 haα).trans
    (Real.rpow_le_rpow (zero_le_one.trans hN1) hN hα.le))
    (Real.rpow_nonneg (zero_le_one.trans hN1) _) ht.le

/-- Original full compact parameter uniformity of the literal stationary
leading ratio, including α, s, all three logarithmic powers and positive
time, on every smaller closed admissible parameter range. -/
theorem actual_fractional_stationary_uniform_compact {a b slo D t₀:ℝ}
    (ha:0<a)(hab:a≤b)(hb:b<1)(hslo:0<slo)(hD:0≤D)(ht₀:0<t₀):
    ∀e>0,∃r₀:ℝ,0<r₀∧∀α∈Icc a b,∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀t∈Icc t₀ 1,∀r∈Ioo 0 r₀,
      ‖actualFractionalKernel α s γ κ τ t r/actualFractionalStationaryMain α s γ κ τ t r-1‖<e:=by
  have hF:actualFresnelConstant≠0:=by
    unfold actualFresnelConstant
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne') (Complex.exp_ne_zero _)
  have hF0:0<‖actualFresnelConstant‖:=norm_pos_iff.mpr hF
  intro e he
  obtain ⟨A,hA,hU⟩:=actualFractional_normalized_compact_uniform ha hb hslo (D:=D)
    (e*‖actualFresnelConstant‖) (mul_pos he hF0)
  have H:∀ᶠ r in 𝓝[>] (0:ℝ),A≤actualStarScale a t₀ r:=
    (actualStarScale_atTop ha (hab.trans_lt hb) ht₀).eventually (eventually_ge_atTop A)
  obtain ⟨r₁,hr₁,hR⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  let r₀:=min r₁ (a*t₀)
  have hr₀:0<r₀:=lt_min hr₁ (mul_pos ha ht₀)
  refine ⟨r₀,hr₀,fun α hαI s hsI γ hγ κ hκ τ hτ t htI r hr=>?_⟩
  have hα:0<α:=ha.trans_le hαI.1
  have hα1:α<1:=hαI.2.trans_lt hb
  have hs:0<s:=hslo.trans_le hsI.1
  let p:FractionalStationaryParameters:=(α,s,γ,κ,τ)
  have hp:p∈actualFractionalParameterBox a b slo D:=⟨hαI,hsI,hγ,hκ,hτ⟩
  let B:ℂ:=(Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant
  have hSqrt:0<Real.sqrt (α*(1-α)/2):=Real.sqrt_pos.mpr (by positivity)
  have hB:B≠0:=mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hSqrt.ne')) hF
  have hB0:0<‖B‖:=norm_pos_iff.mpr hB
  have hBnorm:‖actualFresnelConstant‖≤‖B‖:=by
    have H:Real.sqrt (α*(1-α)/2)≤1:=by
      calc
        _≤Real.sqrt 1:=Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg α,hα1.le])
        _=1:=Real.sqrt_one
    unfold B
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hSqrt]
    exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hSqrt).2 H)
  let N:=actualStarFrequency α t r
  let L:=actualStarScale α t r
  let lam:=t*N^α
  have hr0:0<r:=hr.1
  have ht:0<t:=ht₀.trans_le htI.1
  have ht1:t≤1:=htI.2
  have hL:A≤L:=(hR ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩).trans
    (actualStarScale_mono_alpha_time ha hα1 hαI.1 ht₀ htI.1 hr0 (hr.2.le.trans (min_le_right _ _)))
  have hL1:1≤L:=hA.trans hL
  have hL0:0<L:=zero_lt_one.trans_le hL1
  have hN0:0<N:=actualStarFrequency_pos hα ht hr0
  have hN:L≤N:=by
    change L≤actualStarFrequency α t r
    rw [←actualStarNfromL_scale hα ht hr0]
    exact actualStarNfromL_ge_L hα hα1 ht ht1 hL1
  have hN1:1≤N:=hL1.trans hN
  have hLam:0<lam:=mul_pos ht (Real.rpow_pos_of_pos hN0 _)
  have hLL:L^2=lam:=Real.sq_sqrt hLam.le
  have hX:r*N=α*lam:=actualStarFrequency_phase hα hα1 ht hr0
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs (show 0<s/2 by positivity) γ κ τ
  have E:=actualFractionalPhysicalKernel_exact hα hα1 hs (show 0<s/2 by positivity)
    (show s/2<s by linarith) hC hN1 hLam γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN1 y (zero_lt_one.trans_le hy)).2 hy)
  have hQ:=hU L hL N hN p hp
  change dist (actualFractionalDephase α L*((L:ℂ)*(actualFullOscillationRay α 1 s γ κ τ N (L^2)+
    actualFullOscillationRay α (-1) s γ κ τ N (L^2)))) B<e*‖actualFresnelConstant‖ at hQ
  rw [hLL,←E,dist_eq_norm] at hQ
  have hEq:actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r=
      actualFractionalDephase α L*((L:ℂ)*(((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*
        (2*(Real.pi:ℂ))*actualFractionalKernel α s γ κ τ t r)):=by
    unfold actualFractionalStationaryNormalizer
    change actualFractionalDephase α L*((L:ℂ)*((N^(s-1)*actualLogWeight γ κ τ N:ℝ):ℂ)*(2*(Real.pi:ℂ)))*
       actualFractionalKernel α s γ κ τ t r=_
    ring
  have hq':‖actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B‖<e*‖B‖:=by
    rw [hEq]
    exact hQ.trans_le (mul_le_mul_of_nonneg_left hBnorm he.le)
  have hCross:=actualFractionalStationaryMain_normalized (s:=s) hα hα1 ht hr0 γ κ τ
  change actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalStationaryMain α s γ κ τ t r=B at hCross
  have hA0:actualFractionalStationaryNormalizer α s γ κ τ t r≠0:=by
    intro he
    rw [he,zero_mul] at hCross
    exact hB hCross.symm
  have hM0:actualFractionalStationaryMain α s γ κ τ t r≠0:=by
    intro he
    rw [he,mul_zero] at hCross
    exact hB hCross.symm
  have hRatio:actualFractionalKernel α s γ κ τ t r/actualFractionalStationaryMain α s γ κ τ t r-1=
    (actualFractionalStationaryNormalizer α s γ κ τ t r*actualFractionalKernel α s γ κ τ t r-B)/B:=by
    rw [←hCross]
    field_simp [hA0,hM0] <;> ring
  rw [hRatio,norm_div]
  exact (div_lt_iff₀ hB0).2 hq'

end
end R532
