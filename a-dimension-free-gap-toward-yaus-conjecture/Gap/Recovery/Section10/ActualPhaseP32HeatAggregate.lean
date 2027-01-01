module
public import Gap.Recovery.Section10.ActualPhaseP32HeatFields
public import Gap.Recovery.Section10.ActualPhaseP32RoundTimeIntegrable
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

set_option maxHeartbeats 2000000 in
theorem actual_phase_P32_heat_aggregate (S:ActualPhaseP18Data P δ C hδ)
    {ψ:ℝ→ℝ}(hψ:ContDiff ℝ ∞ ψ)(hψB:∀v,ψ v∈Icc 0 1)
    (freq:ℝ){h:ℝ}(hh:0<h)
    (hR:∀i∈P.indices,Integrable (fun t=>r.s k*(∫x,⟪
      S.second.displacementMarkerGradient (ψ*phaseCos freq) i t x,
      roundH2Gradient (phaseScaledGraph (P:=P) (phaseCos_smooth freq).continuous.measurable (phaseCos_bound freq) h i t) x⟫_ℝ∂round (I k).dim)) (logTime T))
    (hJ:∀i∈P.indices,Integrable (fun t=>r.s k*(∫x,⟪
      S.second.displacementMarkerGradient (ψ*phaseSin freq) i t x,
      roundH2Gradient (phaseScaledGraph (P:=P) (phaseSin_smooth freq).continuous.measurable (phaseSin_bound freq) h i t) x⟫_ℝ∂round (I k).dim)) (logTime T)):
    (∫q,S.second.phaseMarkerField ψ freq q∂P.sec10MarkerHeatLaw h)=
      phaseP32RoundAggregate (P:=P) (phaseCos_smooth freq).continuous.measurable (phaseCos_bound freq)
        (S.second.displacementMarkerGradient (ψ*phaseCos freq)) h+
      phaseP32RoundAggregate (P:=P) (phaseSin_smooth freq).continuous.measurable (phaseSin_bound freq)
        (S.second.displacementMarkerGradient (ψ*phaseSin freq)) h:=by
  let μ:=P.sec10MarkerHeatLaw h
  have hm:μ univ<⊤:=by
    unfold μ
    rw [P.sec10MarkerHeatLaw_mass hh]
    exact S.sec10MarkerStartingMass.trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)
  let _ : IsFiniteMeasure μ:=⟨hm⟩
  let F:=S.second.phaseMarkerField ψ freq
  have hFm:Measurable F:=S.second.phaseMarkerField_measurable hψ.continuous.measurable freq
  have hFi:Integrable F μ:=Integrable.of_bound hFm.aestronglyMeasurable 2
    (ae_of_all _ fun q=>by simpa only [Real.norm_eq_abs] using S.second.phaseMarkerField_bound hψB freq q)
  change (∫q,F q∂μ)=_
  rw [P.sec10MarkerHeatLaw_integral hh hFm hFi]
  unfold phaseP32RoundAggregate
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hW:(P.list.weight i).toReal=(amplitudeLevel i)^2:=by
    change (ENNReal.ofReal (amplitudeLevel i)^2).toReal=_
    rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (amplitudeLevel_pos i).le]
  rw [hW,←mul_add,←integral_add (hR i hi) (hJ i hi)]
  congr 1
  apply integral_congr_ae
  filter_upwards [logTime_ae_pos T] with t ht
  let n:=(I k).dim
  rw [actual_phase_P32_heat_row S hψ hψB freq i hi hh ht]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  apply integral_congr_ae
  apply ae_of_all
  intro x
  unfold F ActualPhaseSecondMarkerData.phaseMarkerField RecoveryRetainedSelection.phasePairStart
    RecoveryRetainedSelection.phasePairEnd RecoveryRetainedSelection.phasePairDifference
    ActualPhaseSecondMarkerData.displacementMarkerOnArea RecoveryRetainedSelection.sec10U markerPhase
  simp only [hi,if_true,Function.comp_apply]
  ring
end YauGap.Recovery
