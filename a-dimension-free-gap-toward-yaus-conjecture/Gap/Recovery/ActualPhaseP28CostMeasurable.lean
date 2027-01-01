module
public import Gap.Recovery.Section10.ActualPhaseP27CostMeasurable
public import Gap.Recovery.ActualPhaseLocalizedResidualSupport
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

theorem p27_band_integral_measurable (i:ℕ){g:Amb (I k).dim→ℝ}(hg:Measurable g):
    Measurable (fun t=>∫x in P.phaseSupportBand i t,g x∂round (I k).dim):=by
  let n:=(I k).dim
  have hV:Measurable (fun q:ℝ×Amb n=>(P.Q i).scale q.1 q.2):=(P.Q i).scale_joint_measurable (r.scale_pos k).le
  let E:Set (ℝ×Amb n):={q|q.2∈P.phaseSupportBand i q.1}
  have hE:MeasurableSet E:=
    (measurableSet_Icc.preimage (((r.smooth k).2.1.continuous.measurable.div_const _).comp measurable_snd)).inter
      ((measurableSet_Icc (a:=(1/8:ℝ)*r.s k) (b:=16*r.s k)).preimage hV)
  have hI:Measurable (fun t:ℝ=>∫x,E.indicator (g∘Prod.snd) (t,x)∂round n):=
    (((hg.comp measurable_snd).indicator hE).stronglyMeasurable.integral_prod_right').measurable
  have hEq:(fun t=>∫x in P.phaseSupportBand i t,g x∂round n)=fun t=>∫x,E.indicator (g∘Prod.snd) (t,x)∂round n:=by
    funext t
    rw [←integral_indicator (P.phaseSupportBand_measurable i t)]
    rfl
  rw [hEq]
  exact hI

theorem p28_current_cost_measurable (i:ℕ)(hi:i∈P.indices):
    Measurable (p27Z (P:=P) i)∧Measurable (p27Y (P:=P) i)∧
    Measurable (fun t=>∫x,⟪(I k).A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂weighted (I k).ρ):=by
  let n:=(I k).dim
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ:=(I k).pair.2.2.1.1
  have hZ:=p27_band_integral_measurable (P:=P) i ((Lp.stronglyMeasurable (roundGraphCorrectedTensor (I k).A
      (I k).pair.2.1.continuous (r.s k) (P.phasePredecessor i))).measurable.norm.pow_const 2)
  have hY:=p27_band_integral_measurable (P:=P) i ((Lp.stronglyMeasurable (roundH2Gradient (P.phasePredecessor i))).measurable.norm.pow_const 2)
  have hAm:Measurable (fun q:ℝ×Amb n=>(I k).A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hD:=S.wJets.hdm i hi
  exact ⟨hZ,hY,(((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk hD)).inner hD).stronglyMeasurable.integral_prod_right'.measurable⟩

theorem localizedH_measurable {φ:ℝ→ℝ}(hφ:Measurable φ)(ℓ:ℝ)(i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (S.localizedH φ ℓ i)):=by
  have hF:Measurable (S.second.F i):=(S.second.fields i hi).1
  have hM:Measurable (localizedMajorValue (r:=r) (p:=p) (k:=k) i):=(Lp.stronglyMeasurable _).measurable.const_smul _
  exact (((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp hF).mul
    ((phaseUpperCutoff_smooth ℓ).continuous.measurable.comp (hM.comp measurable_snd))).mul
      (hφ.comp ((P.list.f_smooth i).continuous.measurable.comp measurable_snd))

end ActualPhaseP18Data
end YauGap.Recovery
