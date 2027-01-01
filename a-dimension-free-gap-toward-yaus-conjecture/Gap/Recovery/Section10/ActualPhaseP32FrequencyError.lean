module
public import Gap.Recovery.Section10.ActualPhaseP32InitialHeat
public import Gap.Recovery.Section10.ActualPhaseP32HeatAggregate
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
open ActualPhaseP18Data

set_option maxHeartbeats 1800000 in
theorem actual_phase_P32_frequency_error (S:ActualPhaseP18Data P δ C hδ)
    {ψ:ℝ→ℝ}(hψ:Measurable ψ)(hψB:∀v,ψ v∈Icc 0 1)
    (freq:ℝ){h:ℝ}(hh:0<h):
    P.list.physicalFrequencyBracket h freq≤
      ENNReal.ofReal |∫q,S.second.phaseMarkerField ψ freq q∂P.sec10MarkerHeatLaw h|+
      (∫⁻q,ENNReal.ofReal |S.second.displacementMarkerDifference ψ q|∂P.sec10MarkerHeatLaw h)+
      2*(∫⁻q,ENNReal.ofReal (S.second.phaseInitialError ψ (P.phasePairStart q))∂P.sec10MarkerHeatLaw h):=by
  let μ:=P.sec10MarkerHeatLaw h
  have hm:μ univ<⊤:=by
    unfold μ
    rw [P.sec10MarkerHeatLaw_mass hh]
    exact S.sec10MarkerStartingMass.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
  let _ : IsFiniteMeasure μ:=⟨hm⟩
  let F:=S.second.phaseMarkerField ψ freq
  let A:=P.phaseActivationField freq
  let E(q:RecoveryRetainedSelection.PhasePairSample (I k).dim):=|S.second.displacementMarkerDifference ψ q|
  let R(q:RecoveryRetainedSelection.PhasePairSample (I k).dim):=S.second.phaseInitialError ψ (P.phasePairStart q)
  have hFm:Measurable F:=S.second.phaseMarkerField_measurable hψ freq
  have hFi:Integrable F μ:=Integrable.of_bound hFm.aestronglyMeasurable 2
    (ae_of_all _ fun q=>by simpa only [Real.norm_eq_abs] using S.second.phaseMarkerField_bound hψB freq q)
  have hAm:Measurable A:=P.phaseActivationField_measurable freq
  have hA₀:∀q,0≤A q:=fun q=>(P.phaseActivationField_bounds freq q).1
  have hAi:Integrable A μ:=Integrable.of_bound hAm.aestronglyMeasurable 2
    (ae_of_all _ fun q=>by rw [Real.norm_eq_abs,abs_of_nonneg (hA₀ q)];exact (P.phaseActivationField_bounds freq q).2)
  have hEm:Measurable E:=continuous_abs.measurable.comp (S.second.displacementMarkerDifference_measurable hψ)
  have hRm:Measurable R:=(S.second.phaseInitialError_measurable hψ).comp P.phasePairStart_measurable
  have hErr:ENNReal.ofReal |∫q,A q-F q∂μ|≤
      (∫⁻q,ENNReal.ofReal (E q)∂μ)+2*(∫⁻q,ENNReal.ofReal (R q)∂μ):=by
    refine (phase_signed_lintegral_abs μ (fun q=>A q-F q)).trans ?_
    calc
      _≤∫⁻q,ENNReal.ofReal (E q)+2*ENNReal.ofReal (R q)∂μ:=by
        apply lintegral_mono
        intro q
        dsimp only
        rw [abs_sub_comm,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
          ←ENNReal.ofReal_add (show 0≤E q from abs_nonneg _) (mul_nonneg (by norm_num) (show 0≤R q from abs_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (S.second.phaseHeatDifference_bound ψ freq q)
      _=_:=by
        have hRm':Measurable (fun q=>2*ENNReal.ofReal (R q)):=measurable_const.mul hRm.ennreal_ofReal
        rw [lintegral_add_right _ hRm',lintegral_const_mul _ hRm.ennreal_ofReal]
  rw [integral_sub hAi hFi] at hErr
  rw [←P.phaseActivationField_frequency h freq,←ofReal_integral_eq_lintegral_ofReal hAi (ae_of_all _ hA₀)]
  change ENNReal.ofReal (∫q,A q∂μ)≤ENNReal.ofReal |∫q,F q∂μ|+(∫⁻q,ENNReal.ofReal (E q)∂μ)+2*(∫⁻q,ENNReal.ofReal (R q)∂μ)
  have hReal:(∫q,A q∂μ)≤|∫q,F q∂μ|+|(∫q,A q∂μ)-(∫q,F q∂μ)|:=by
    linarith only [le_abs_self (∫q,F q∂μ),le_abs_self ((∫q,A q∂μ)-(∫q,F q∂μ))]
  refine (ENNReal.ofReal_le_ofReal hReal).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),add_assoc]
  exact add_le_add le_rfl hErr
end YauGap.Recovery
