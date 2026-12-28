module
public import R545.ActualCriticalAmplitudeEnergy
public import R545.ActualCriticalDensityInterface

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 9000000

theorem actualPositiveDensity_mass {d:ℕ}(f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (hI:Integrable f):(actualPositiveDensity f).real univ=∫x,f x := by
  have H:actualPositiveDensity f univ=ENNReal.ofReal (∫x,f x):=by
    unfold actualPositiveDensity
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall h0)]
  rw[Measure.real,H,ENNReal.toReal_ofReal (integral_nonneg h0)]

theorem densityGraphBallMoment_le_box {d:ℕ}{q R:ℝ}(hq:0<q)
    (f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(hI:Integrable f)
    (hMass:(∫x,f x)≤1):
    actualOpenRealMoment ((actualPositiveDensity f).map (paraboloidMap (d:=d))) q R≤
      actualBoxEnergy (densityGraphFourier f) q R := by
  let ν:=actualPositiveDensity f
  letI:IsFiniteMeasure ν:=actualPositiveDensity_finite f hI h0
  let μ:=ν.map (paraboloidMap (d:=d))
  letI:IsFiniteMeasure μ:=inferInstance
  have hm:μ.real univ≤1:=by
    unfold Measure.real μ
    rw[Measure.map_apply (paraboloidMap_continuous d).measurable MeasurableSet.univ,preimage_univ]
    change ν.real univ≤1
    exact (actualPositiveDensity_mass f hf h0 hI).le.trans hMass
  let F:=fun ξ:EVec (d+1)=>‖fourierMeasure μ ξ‖^q
  have hM:Measurable F:=by
    unfold F fourierMeasure
    exact (continuous_charFun.measurable.comp (by fun_prop)).norm.pow_const _
  have hF0:∀ξ,0≤F ξ:=fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hBound:∀ξ,F ξ≤1:=by
    intro ξ
    unfold F fourierMeasure
    exact Real.rpow_le_one (norm_nonneg _) ((norm_charFun_le _).trans hm) hq.le
  letI:IsFiniteMeasure (volume.restrict (ball (0:EVec (d+1)) R)):=⟨by
    rw[Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_ball_lt_top⟩
  have hIball:IntegrableOn F (ball 0 R):=
    (integrable_const (1:ℝ)).mono hM.aestronglyMeasurable (Eventually.of_forall fun ξ=>by
      rw[Real.norm_of_nonneg (hF0 ξ),norm_one];exact hBound ξ)
  have hFF:Measurable (densityGraphFourier f):=densityGraphFourier_measurable f hI h0
  have hFB:∀p,‖densityGraphFourier f p‖≤1:=fun p=>(densityGraphFourier_norm_le f hf h0 hI p).trans hMass
  have hIB:=actual_boxEnergy_integrable (R:=R) hq (densityGraphFourier f) hFF hFB
  have hIB':IntegrableOn (fun p=>‖densityGraphFourier f p‖^q) (graphFrequencyBox d R) (volume.prod volume):=
    (integrable_indicator_iff (graphFrequencyBox_measurable d R)).mp hIB
  have H:=graphProduct_ball_moment_le R (fun ξ=>ENNReal.ofReal (F ξ)) hM.ennreal_ofReal
  change (∫⁻ξ in ball 0 R,ENNReal.ofReal (F ξ))≤
    ∫⁻p in graphFrequencyBox d R,ENNReal.ofReal (‖densityGraphFourier f p‖^q)∂volume.prod volume at H
  rw[←ofReal_integral_eq_lintegral_ofReal hIball (Eventually.of_forall hF0),
    ←ofReal_integral_eq_lintegral_ofReal hIB' (Eventually.of_forall fun p=>Real.rpow_nonneg (norm_nonneg _) _)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _)).1 H

/-- The actual finite-time critical density interface is discharged for all
nonnegative L¹∩L² densities (mass at most one) with the stated ball support.
The finite frequency box and amplitude decomposition introduce an additional
logarithmic power compared with the internal display (TT); this suffices for
every prescribed positive power loss, with no restriction on the density. -/
theorem actual_critical_density_bound (d:ℕ)(hd:0<d):ActualCriticalDensityBound d := by
  intro η hη
  let q:=paraboloidCriticalExponent d
  have hq:2<q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[q,paraboloidCriticalExponent]
    linarith [show 0<4/(d:ℝ) by positivity]
  have hq0:0<q:=by linarith
  obtain ⟨C,hC,hBudget⟩:=actual_band_count_log_budget hq0 hη
    (show 0≤2*actualUnitBallVolume d by have h:=actualUnitBallVolume_pos d;positivity) (d+1)
  let D:=criticalDualConstant d
  let A:=2+(2*D)^q*C
  have hD:0≤D:=criticalDualConstant_nonneg d
  have hA:0≤A:=by dsimp[A];positivity
  refine ⟨A,hA,?_⟩
  intro R L hR hL f hf h0 hI hI2 hMass hSupp
  let V:=actualBoxVolume d R
  let N:=actualBandCount V
  let T:=criticalTimeLog R L
  let S:=∫x,f x^2
  let E:=actualBoxEnergy (densityGraphFourier f) q R
  let X:=R*L
  have hX:1≤X:=by dsimp[X];nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hL)]
  have hT:0<T:=criticalTimeLog_pos hR hL
  have hS:0≤S:=integral_nonneg fun _=>sq_nonneg _
  have hE:0≤E:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hV:0≤V:=actualBoxVolume_nonneg d R
  have hVb:V≤(2*actualUnitBallVolume d)*X^(d+1):=by
    rw[show V=2*actualUnitBallVolume d*R^(d+1) from actualBoxVolume_eq hd hR]
    apply mul_le_mul_of_nonneg_left _ (by have h:=actualUnitBallVolume_pos d;positivity)
    apply pow_le_pow_left₀ (by linarith)
    dsimp[X]
    exact le_mul_of_one_le_right (by linarith) hL
  have hB:(N:ℝ)^q*T≤C*X^η:=by
    -- Here N is the actual natural count; its cast in the real exponent is explicit.
    exact hBudget R L V hR hL hV hVb
  have hDual:=actual_critical_amplitude_energy hd hR hL f hf h0 hI hI2 hMass hSupp
  have hE1:E≤1+(D*(N:ℝ)*T^(1/q))*Real.sqrt S*E^((q-1)/q):=hDual
  have hE2:=actual_critical_energy_scalar hq hE
    (show 0≤D*(N:ℝ)*T^(1/q) by positivity) hS hE1
  have hEq:(2*(D*(N:ℝ)*T^(1/q)))^q=(2*D)^q*(N:ℝ)^q*T:=by
    rw[show 2*(D*(N:ℝ)*T^(1/q))=(2*D)*(N:ℝ)*T^(1/q) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hT.le _),
      Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hT.le,
      show (1/q)*q=1 by field_simp,Real.rpow_one]
  rw[hEq] at hE2
  have hXη:1≤X^η:=Real.one_le_rpow hX hη.le
  have hBound:E≤A*X^η*(1+S^(q/2)):=by
    refine hE2.trans ?_
    have hP:0≤(2*D)^q:=Real.rpow_nonneg (by positivity) _
    have hSP:0≤S^(q/2):=Real.rpow_nonneg hS _
    have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hP) hSP
    dsimp[A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hXη) hSP,show 0≤(2*D)^q*C*X^η by positivity]
  exact (densityGraphBallMoment_le_box hq0 f hf h0 hI hMass).trans hBound

end
end R545.Actual
