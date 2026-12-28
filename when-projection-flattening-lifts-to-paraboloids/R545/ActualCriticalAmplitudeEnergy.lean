module
public import R545.ActualCriticalBandDual
public import R545.ActualAmplitudeDecomposition
public import R545.ActualCriticalScalarBudget
public import R545.ActualCriticalDensityInterface

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter Finset
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

def actualBoxVolume (d:ℕ)(R:ℝ):ℝ :=
  ((volume:Measure (EVec d)).prod (volume:Measure ℝ)).real (graphFrequencyBox d R)

theorem graphFrequencyBox_measure_finite (d:ℕ)(R:ℝ):
    ((volume:Measure (EVec d)).prod (volume:Measure ℝ)) (graphFrequencyBox d R)<∞ := by
  unfold graphFrequencyBox
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_Icc_lt_top

theorem actualBoxVolume_nonneg (d:ℕ)(R:ℝ):0≤actualBoxVolume d R:=measureReal_nonneg

theorem actualBoxVolume_eq {d:ℕ}(hd:0<d){R:ℝ}(hR:1≤R):
    actualBoxVolume d R=2*actualUnitBallVolume d*R^(d+1):=by
  haveI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hR0:0≤R:=by linarith
  unfold actualBoxVolume graphFrequencyBox Measure.real
  rw [Measure.prod_prod,ENNReal.toReal_mul,EuclideanSpace.volume_closedBall,Real.volume_Icc,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR0]
  simp only [Fintype.card_fin]
  have h:0≤Real.sqrt Real.pi ^ d / Real.Gamma ((d:ℝ)/2+1):=(actualUnitBallVolume_pos d).le
  rw [ENNReal.toReal_ofReal h,ENNReal.toReal_ofReal (by linarith:0≤R- -R)]
  unfold actualUnitBallVolume
  rw [pow_succ]
  ring

def actualBoxEnergy {d:ℕ}(F:EVec d×ℝ→ℂ)(q R:ℝ):ℝ :=
  ∫p in graphFrequencyBox d R,‖F p‖^q∂volume.prod volume

theorem actual_boxEnergy_integrable {d:ℕ}{q R:ℝ}(hq:0<q)(F:EVec d×ℝ→ℂ)
    (hF:Measurable F)(hB:∀p,‖F p‖≤1):
    Integrable ((graphFrequencyBox d R).indicator (fun p=>‖F p‖^q)) (volume.prod volume) := by
  let B:=graphFrequencyBox d R
  let μ:Measure (EVec d×ℝ):=volume.prod volume
  have hBm:MeasurableSet B:=graphFrequencyBox_measurable d R
  have hV:μ B<∞:=graphFrequencyBox_measure_finite d R
  have hI:Integrable (B.indicator (fun _=>(1:ℝ))) μ:=
    (integrableOn_const (C:=(1:ℝ)) hV.ne).integrable_indicator hBm
  exact hI.mono ((hF.norm.pow_const q).indicator hBm).aestronglyMeasurable (Eventually.of_forall fun p=>by
    by_cases hp:p∈B
    · rw[indicator_of_mem hp,indicator_of_mem hp,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),norm_one]
      exact Real.rpow_le_one (norm_nonneg _) (hB _) hq.le
    · rw[indicator_of_notMem hp,indicator_of_notMem hp])

theorem actual_critical_amplitude_energy {d:ℕ}(hd:0<d){R L:ℝ}(hR:1≤R)(hL:1≤L)
    (f:EVec d→ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(hI:Integrable f)(hI2:Integrable (fun x=>f x^2))
    (hMass:(∫x,f x)≤1)(hSupp:∀ᵐx∂volume,x∉closedBall 0 (2*L)→f x=0):
    let q:=paraboloidCriticalExponent d
    let E:=actualBoxEnergy (densityGraphFourier f) q R
    let N:=actualBandCount (actualBoxVolume d R)
    E≤1+(criticalDualConstant d*(N:ℝ)*(criticalTimeLog R L)^(1/q))*Real.sqrt (∫x,f x^2)*E^((q-1)/q) := by
  let q:=paraboloidCriticalExponent d
  let r:=q/(q-1)
  let μ:Measure (EVec d×ℝ):=volume.prod volume
  let B:=graphFrequencyBox d R
  let V:=actualBoxVolume d R
  let E:=actualBoxEnergy (densityGraphFourier f) q R
  let N:=actualBandCount V
  let F:=densityGraphFourier f
  let G:=actualDualAmplitude q F B
  let D:=criticalDualConstant d*Real.sqrt (∫x,f x^2)*E^((q-1)/q)*(criticalTimeLog R L)^(1/q)
  have hq:2<q:=by
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    dsimp[q,paraboloidCriticalExponent]
    linarith [show 0<4/(d:ℝ) by positivity]
  have hq0:0<q:=by linarith
  have hr:0<r:=div_pos hq0 (by linarith)
  have hExp:0≤(q-1)/q:=div_nonneg (by linarith) hq0.le
  have hF:Measurable F:=densityGraphFourier_measurable f hI h0
  have hF1:∀p,‖F p‖≤1:=fun p=>(densityGraphFourier_norm_le f hf h0 hI p).trans hMass
  have hBm:MeasurableSet B:=graphFrequencyBox_measurable d R
  have hG:Measurable G:=actualDualAmplitude_measurable F hF B hBm
  have hG1:∀p,‖G p‖≤1:=actualDualAmplitude_norm_le hq F B hF1
  have hGS:∀p∉B,G p=0:=actualDualAmplitude_outside q F B
  have hE0:0≤E:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
  have hPE:(∫p,‖G p‖^r ∂μ)=E:=by
    change (∫p,‖actualDualAmplitude q F B p‖^(q/(q-1))∂μ)=E
    simp_rw [actualDualAmplitude_power hq F B]
    exact integral_indicator hBm
  have hBand (j:ℕ):‖∫p,F p*conj (actualAmplitudeBand G j p)∂μ‖≤D:=by
    let Z:=actualAmplitudeBand G j
    have hZ:Measurable Z:=actualAmplitudeBand_measurable G hG j
    have hZS:∀p∉B,Z p=0:=fun p hp=>actualAmplitudeBand_outside G j p (hGS p hp)
    have hZB:∀p,‖Z p‖≤1:=fun p=>(actualAmplitudeBand_norm_le G j p).trans (hG1 p)
    have hPI:=actual_graph_test_power_integrable (by norm_num:0≤(1:ℝ)) hr G hG hG1 hGS
    have hZI:=actual_graph_test_power_integrable (by norm_num:0≤(1:ℝ)) hr Z hZ hZB hZS
    have hBound:(∫p,‖Z p‖^r∂μ)≤E:=by
      rw [←hPE]
      exact integral_mono hZI hPI (fun p=>Real.rpow_le_rpow (norm_nonneg _) (actualAmplitudeBand_norm_le G j p) hr.le)
    have h:=actual_critical_band_dual hd hR hL (actualBandCut_pos (j+1)) f hf h0 hI hI2 hSupp Z hZ hZS (actualAmplitudeBand_range G j)
    refine h.trans ?_
    change criticalDualConstant d*Real.sqrt (∫x,f x^2)*(∫p,‖Z p‖^r∂μ)^((q-1)/q)*(criticalTimeLog R L)^(1/q)≤D
    dsimp[D]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (criticalTimeLog_pos hR hL).le _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (criticalDualConstant_nonneg d) (Real.sqrt_nonneg _))
    exact Real.rpow_le_rpow (integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _) hBound hExp
  have hLow:‖∫p,F p*conj (actualAmplitudeLow G N p)∂μ‖≤1:=by
    let W:=actualAmplitudeLow G N
    have hW:Measurable W:=actualAmplitudeLow_measurable G hG N
    have hWB:∀p,‖W p‖≤actualBandCut N:=actualAmplitudeLow_norm G N
    have hWS:∀p∉B,W p=0:=fun p hp=>actualAmplitudeLow_outside G N p (hGS p hp)
    have hP:Integrable (fun p=>F p*conj (W p)) μ:=
      actual_box_test_integrable (actualBandCut_pos N).le _ (hF.mul (Complex.continuous_conj.measurable.comp hW))
        (fun p=>by rw[norm_mul,Complex.norm_conj];exact mul_le_of_le_one_left (norm_nonneg _) (hF1 p) |>.trans (hWB p))
        (fun p hp=>by rw[hWS p hp,map_zero,mul_zero])
    have hV:(μ B)<∞:=graphFrequencyBox_measure_finite d R
    have hConst:Integrable (B.indicator (fun _=>actualBandCut N)) μ:=
      (integrableOn_const (C:=actualBandCut N) hV.ne).integrable_indicator hBm
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hP.norm hConst (fun p=>?_)).trans ?_)
    · by_cases hp:p∈B
      · rw[indicator_of_mem hp,norm_mul,Complex.norm_conj];exact (mul_le_of_le_one_left (norm_nonneg _) (hF1 p)).trans (hWB p)
      · rw[indicator_of_notMem hp,hWS p hp,map_zero,mul_zero,norm_zero]
    · rw [integral_indicator hBm,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,mul_comm]
      change actualBandCut N*V≤1
      exact actualBandCount_tail (actualBoxVolume_nonneg d R)
  have hBI (j:ℕ):Integrable (fun p=>F p*conj (actualAmplitudeBand G j p)) μ:=
    actual_box_test_integrable (show (0:ℝ)≤1 by norm_num) _ (hF.mul (Complex.continuous_conj.measurable.comp (actualAmplitudeBand_measurable G hG j)))
      (fun p=>by rw[norm_mul,Complex.norm_conj];exact (mul_le_of_le_one_left (norm_nonneg _) (hF1 p)).trans ((actualAmplitudeBand_norm_le G j p).trans (hG1 p)))
      (fun p hp=>by rw[actualAmplitudeBand_outside G j p (hGS p hp),map_zero,mul_zero])
  have hLI:Integrable (fun p=>F p*conj (actualAmplitudeLow G N p)) μ:=
    actual_box_test_integrable (actualBandCut_pos N).le _ (hF.mul (Complex.continuous_conj.measurable.comp (actualAmplitudeLow_measurable G hG N)))
      (fun p=>by rw[norm_mul,Complex.norm_conj];exact (mul_le_of_le_one_left (norm_nonneg _) (hF1 p)).trans (actualAmplitudeLow_norm G N p))
      (fun p hp=>by rw[actualAmplitudeLow_outside G N p (hGS p hp),map_zero,mul_zero])
  have hPair:E=‖∫p,F p*conj (G p)∂μ‖:=by
    change E=‖∫p,F p*conj (actualDualAmplitude q F B p)∂μ‖
    simp_rw [actualDualAmplitude_pair hq F B]
    rw[integral_complex_ofReal,integral_indicator hBm]
    change E=‖(E:ℂ)‖
    rw[Complex.norm_of_nonneg hE0]
  have hsummation:(∫p,F p*conj (G p)∂μ)=
      (∑j∈range N,∫p,F p*conj (actualAmplitudeBand G j p)∂μ)+(∫p,F p*conj (actualAmplitudeLow G N p)∂μ):=by
    calc
      _ = ∫p,((∑j∈range N,F p*conj (actualAmplitudeBand G j p))+F p*conj (actualAmplitudeLow G N p))∂μ:=by
        apply integral_congr_ae;filter_upwards with p
        rw[actualAmplitudeLow_telescoping G hG1 N p,map_add,map_sum,mul_add,Finset.mul_sum]
      _ = _ := by
        rw [integral_add (integrable_finsetSum _ (fun j _=>hBI j)) hLI,integral_finsetSum _ (fun j _=>hBI j)]
  have hSum:‖∑j∈range N,∫p,F p*conj (actualAmplitudeBand G j p)∂μ‖≤(N:ℝ)*D := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _=>hBand j)).trans_eq ?_)
    rw[sum_const,card_range,nsmul_eq_mul]
  have hTotal:E≤(N:ℝ)*D+1 := by
    calc
      E = _ := hPair
      _ = _ := congrArg norm hsummation
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hSum hLow)
  refine hTotal.trans_eq ?_
  change (N:ℝ)*D+1=1+(criticalDualConstant d*(N:ℝ)*(criticalTimeLog R L)^(1/q))*Real.sqrt (∫x,f x^2)*E^((q-1)/q)
  dsimp[D]
  ring

end
end R545.Actual
