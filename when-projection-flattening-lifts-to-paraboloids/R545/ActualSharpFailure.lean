module
public import R545.ActualSharpMoment
public import R545.ActualSharpDensityReal
public import R545.ActualCriticalExponent

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

theorem actual_sharp_supergeometric {p b:ℝ}(hp:0 ≤ p)(hb:0 < b):
    Tendsto (fun n:ℕ=>(sharpOuterWeight n)^p*(sharpRadius n)^(-b)) atTop atTop:=by
  obtain ⟨N,hN⟩:=exists_nat_ge ((p+1)/b)
  have hE:∀ᶠ n:ℕ in atTop,(2:ℝ)^n≤(sharpOuterWeight n)^p*(sharpRadius n)^(-b):=by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnR:(p+1)/b≤(n:ℝ):=hN.trans (by exact_mod_cast hn)
    have h1:p+1≤(n:ℝ)*b:=(div_le_iff₀ hb).1 hnR
    have h2:(n:ℝ)≤((n:ℝ)+1)^2*b-(n:ℝ)*p:=by
      have H:=mul_le_mul_of_nonneg_left h1 (show 0≤(n:ℝ) by positivity)
      nlinarith [mul_nonneg hb.le (show 0 ≤ 2*(n:ℝ)+1 by positivity)]
    have hA:(sharpOuterWeight n)^p=(1/2:ℝ)^((n:ℝ)*p):=by
      rw[sharpOuterWeight,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
    have hB:(sharpRadius n)^(-b)=(1/2:ℝ)^(((n:ℝ)+1)^2*(-b)):=by
      rw[sharpRadius,←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
      push_cast
      rfl
    rw[hA,hB,←Real.rpow_add (by norm_num),one_div,Real.inv_rpow (by norm_num),
      ←Real.rpow_neg (by norm_num),←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  exact tendsto_atTop_mono' atTop hE (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))

theorem actual_sharp_compact_no_subcritical {d:ℕ}(hd:0 < d){p:ℝ}(hp:1 ≤ p)
    (hpq:p < paraboloidCriticalExponent d):
    ∃ε:ℝ,0<ε∧¬∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → 
      actualOpenRealMoment ((sharpCompactLaw d).map (paraboloidMap (d:=d))) p R ≤ C*R^ε:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  let γ:ℝ:=(d+2:ℝ)-(d:ℝ)*p/2
  have hγ:0<γ:=by
    dsimp[γ]
    unfold paraboloidCriticalExponent at hpq
    have H:=mul_lt_mul_of_pos_left hpq hdR
    have Hdiv:(d:ℝ)*(4/(d:ℝ))=4:=by field_simp[hdR.ne'] <;> ring
    rw[mul_add,Hdiv] at H
    linarith
  let ε:=γ/4
  have hε:0<ε:=by dsimp[ε];positivity
  refine ⟨ε,hε,?_⟩
  rintro ⟨C,hC,H⟩
  letI:=sharpCompactLaw_probability d
  let Z:=sharpTotalWeight d
  let P:ℝ:=(1/(4*Z))^p
  have hZ:0 < Z:=sharpTotalWeight_pos d
  have hP:0 < P:=by dsimp[P,Z];positivity
  have hU:=actual_sharp_supergeometric (p:=p) (b:=γ/2) (by linarith) (by positivity)
  obtain ⟨n,hn⟩:=((tendsto_atTop.1 hU) (sharpFreqTestConst d*C/P+1)).exists
  let r:=sharpRadius n
  have hr:0 < r:=sharpRadius_pos n
  have hr1:r ≤ 1:=sharpRadius_le_one n
  have hR1:1 ≤ r⁻¹^2:=one_le_pow₀ ((one_le_inv₀ hr).2 hr1)
  have hMom:=actual_sharp_law_moment hr hr1 hp (sharpCompactLaw d)
  have hMass:sharpBallWeight d n/Z≤(sharpCompactLaw d).real (closedBall 0 r):=by
    exact (by
      have H:=ENNReal.toReal_mono (measure_ne_top _ _) (sharpCompactLaw_ball_mass d n)
      rw[ENNReal.toReal_ofReal (div_nonneg (sharpBallWeight_pos d n).le hZ.le)] at H
      exact H)
  have hL:(sharpBallWeight d n/Z/4)^p≤((sharpCompactLaw d).real (closedBall 0 r)/4)^p:=
    Real.rpow_le_rpow (div_nonneg (div_nonneg (sharpBallWeight_pos d n).le hZ.le) (by norm_num))
      (by linarith) (by linarith)
  have hTot:=hL.trans (hMom.trans (mul_le_mul_of_nonneg_left (H _ hR1)
    (mul_nonneg (sharpFreqTestConst_pos d).le (by positivity))))
  have hLeft:(sharpBallWeight d n/Z/4)^p=P*(sharpOuterWeight n)^p*r^((d:ℝ)*p/2):=by
    have hW:0 ≤ sharpOuterWeight n:=by unfold sharpOuterWeight;positivity
    have hZ4:0 ≤ 1/(4*Z):=by positivity
    have hR0:0 ≤ r^((d:ℝ)/2):=Real.rpow_nonneg hr.le _
    rw[sharpBallWeight,show sharpOuterWeight n*(sharpRadius n)^((d:ℝ)/2)/Z/4=
      (1/(4*Z))*sharpOuterWeight n*r^((d:ℝ)/2) by dsimp[r];field_simp[hZ.ne'] <;> ring,
      Real.mul_rpow (mul_nonneg hZ4 hW) hR0,Real.mul_rpow hZ4 hW,
      ←Real.rpow_mul hr.le]
    dsimp[P];rw[show (d:ℝ)/2*p=(d:ℝ)*p/2 by ring]
  have hRight:(sharpFreqTestConst d*r^(d+2))*(C*(r⁻¹^2)^ε)=
      sharpFreqTestConst d*C*r^((d:ℝ)*p/2+γ/2):=by
    rw[←Real.rpow_natCast,←Real.rpow_natCast (x:=r⁻¹),←Real.rpow_mul (inv_nonneg.mpr hr.le),
      Real.inv_rpow hr.le,←Real.rpow_neg hr.le]
    norm_num only[Nat.cast_ofNat]
    rw[show sharpFreqTestConst d*r^((d+2:ℕ):ℝ)*(C*r^(-(2*ε)))=
      sharpFreqTestConst d*C*(r^((d+2:ℕ):ℝ)*r^(-(2*ε))) by ring,←Real.rpow_add hr]
    congr 2
    dsimp[ε,γ]
    push_cast
    ring
  rw[hLeft,hRight] at hTot
  have hEx:r^((d:ℝ)*p/2+γ/2)=r^((d:ℝ)*p/2)*r^(γ/2):=Real.rpow_add hr _ _
  rw[hEx] at hTot
  have hCancel:P*(sharpOuterWeight n)^p ≤ sharpFreqTestConst d*C*r^(γ/2):=by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr _)).mp
    convert hTot using 1 <;> ring
  have hContr:P*(sharpOuterWeight n)^p*r^(- (γ/2))≤ sharpFreqTestConst d*C:=by
    rw[Real.rpow_neg hr.le,←div_eq_mul_inv]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).2 hCancel
  have hn':sharpFreqTestConst d*C < P*((sharpOuterWeight n)^p*r^(- (γ/2))):=by
    have h:=mul_le_mul_of_nonneg_left hn hP.le
    rw[mul_add,show P*(sharpFreqTestConst d*C/P)=sharpFreqTestConst d*C by field_simp,
      mul_one] at h
    linarith
  exact (not_lt_of_ge hContr) (by convert hn' using 1 <;> ring)

theorem actual_sharp_compact_no_smaller {d:ℕ}(hd:0 < d){p:ℝ}(hp:0 < p)
    (hpq:p < paraboloidCriticalExponent d):
    ∃ε:ℝ,0<ε∧¬∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → 
      actualOpenRealMoment ((sharpCompactLaw d).map (paraboloidMap (d:=d))) p R ≤ C*R^ε:=by
  by_cases hp1:1 ≤ p
  · exact actual_sharp_compact_no_subcritical hd hp1 hpq
  · have hq:1 < paraboloidCriticalExponent d:=by
      unfold paraboloidCriticalExponent
      have hdR:0 < (d:ℝ):=by exact_mod_cast hd
      have h:0 < 4/(d:ℝ):=by positivity
      linarith
    obtain ⟨ε,hε,H⟩:=actual_sharp_compact_no_subcritical hd (p:=1) le_rfl hq
    refine ⟨ε,hε,?_⟩
    rintro ⟨C,hC,HC⟩
    letI:=sharpCompactLaw_probability d
    let σ:=(sharpCompactLaw d).map (paraboloidMap (d:=d))
    letI:IsProbabilityMeasure σ:=(Measure.isProbabilityMeasure_map_iff (paraboloidMap_continuous d).measurable.aemeasurable).2 inferInstance
    apply H
    refine ⟨C,hC,fun R hR=>?_⟩
    refine (integral_mono ((actual_realMoment_integrable σ zero_le_one 0 R).mono_set ball_subset_closedBall)
      ((actual_realMoment_integrable σ hp.le 0 R).mono_set ball_subset_closedBall) (fun ξ=>?_)).trans (HC R hR)
    rw[Real.rpow_one]
    have hN:‖fourierMeasure σ ξ‖≤1:=by unfold fourierMeasure;exact norm_charFun_le_one _
    simpa only[Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hN hp.le (le_of_not_ge hp1)

/-- Literal sharpness clause in Theorem 1.1(3). The same compact probability
has a genuine L² density, satisfied base second moments, and fails every
fixed exponent below 2+4/d. -/
theorem actual_paraboloid_critical_sharpness {d:ℕ}(hd:0 < d):
    ∃μ:Measure (EVec d),IsProbabilityMeasure μ∧μ (closedBall 0 1)ᶜ=0∧
      (∃f:EVec d → ℝ,Measurable f∧(∀x,0 ≤ f x)∧MemLp f 2 volume∧μ=actualPositiveDensity f)∧
      fullProjectionSecondMoment μ∧
      ∀p:ℝ,0 < p → p < paraboloidCriticalExponent d → 
        ∃ε:ℝ,0<ε∧¬∃C:ℝ,0 ≤ C∧∀R:ℝ,1 ≤ R → 
          actualOpenRealMoment (μ.map (paraboloidMap (d:=d))) p R ≤ C*R^ε:=by
  obtain ⟨hP,hK,hEq,hL2,hM,_⟩:=actual_sharp_compact_base hd
  exact ⟨sharpCompactLaw d,hP,hK,⟨sharpNormalizedDensity d,sharpNormalizedDensity_measurable d,
    fun _=>ENNReal.toReal_nonneg,hL2,hEq⟩,hM,fun p hp hpq=>actual_sharp_compact_no_smaller hd hp hpq⟩

end
end R545.Actual
