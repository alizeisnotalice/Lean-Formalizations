module
public import Gap.Recovery.Section10.ActualPhaseP27CostLIntegral

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem p27_band_lintegral_measurable (i:ℕ){g:Amb (I k).dim→ℝ≥0∞}(hg:Measurable g):
    Measurable (fun t=>∫⁻x in P.phaseSupportBand i t,g x∂round (I k).dim):=by
  let n:=(I k).dim
  have hV:Measurable (fun q:ℝ×Amb n=>(P.Q i).scale q.1 q.2):=(P.Q i).scale_joint_measurable (r.scale_pos k).le
  let E: Set (ℝ×Amb n):={q|q.2∈P.phaseSupportBand i q.1}
  have hE:MeasurableSet E:=
    (measurableSet_Icc.preimage (((r.smooth k).2.1.continuous.measurable.div_const _).comp measurable_snd)).inter
      ((measurableSet_Icc (a:=(1/8:ℝ)*r.s k) (b:=16*r.s k)).preimage hV)
  have hI:Measurable (fun t:ℝ=>∫⁻x,E.indicator (g∘Prod.snd) (t,x)∂round n):=
    ((hg.comp measurable_snd).indicator hE).lintegral_prod_right'
  have hEq:(fun t=>∫⁻x in P.phaseSupportBand i t,g x∂round n)=
      fun t=>∫⁻x,E.indicator (g∘Prod.snd) (t,x)∂round n:=by
    funext t
    rw [←lintegral_indicator (P.phaseSupportBand_measurable i t)]
    rfl
  rw [hEq]
  exact hI

theorem p27_cost_measurable (i:ℕ)(hi:i∈P.indices):
    Measurable (p27ZL (P:=P) i)∧Measurable (p27YL (P:=P) i)∧Measurable (p27NL (P:=P) i)∧
      Measurable (S.p27FL i)∧Measurable (S.p27ML i):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  let A:=(I k).A
  have hAm:Measurable (fun q:ℝ×Amb n=>A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hWM:Measurable (P.Q i).weight:=by
    unfold CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun z _=>((((Lp.stronglyMeasurable
      (weightedH2Value (p k) ((P.Q i).component z).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  have hV:=S.second.enlarged_value_measurable i hi
  have hD:=S.second.enlarged_gradient_measurable S.ψJets i hi
  have hF:=S.nonoscD₀_measurable i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact p27_band_lintegral_measurable (P:=P) i ((Lp.stronglyMeasurable (roundGraphCorrectedTensor (I k).A
      (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i))).measurable.norm.pow_const 2).ennreal_ofReal
  · exact p27_band_lintegral_measurable (P:=P) i ((Lp.stronglyMeasurable (roundH2Gradient (P.phasePredecessor i))).measurable.norm.pow_const 2).ennreal_ofReal
  · apply p27_band_lintegral_measurable (P:=P) i
    exact ((((I k).pair.1.continuous.mul (P.list.f_smooth i).continuous).pow 2).mul
      (continuous_const.sub (((tensorCoordinatesCLM n).continuous.comp
      (continuous_proj.sub (I k).pair.2.1.continuous)).norm.pow 2))).measurable.ennreal_ofReal
  · unfold p27FL currentFisher
    exact (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk hF)).inner hF |>.div
      (hWM.comp measurable_snd)).ennreal_ofReal.lintegral_prod_right'
  · unfold p27ML weakFisherDensity
    exact hV.ennreal_ofReal.lintegral_prod_right'.add
      ((((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk hD)).inner hD).div hV).ennreal_ofReal.lintegral_prod_right'

end ActualPhaseP18Data
end YauGap.Recovery
