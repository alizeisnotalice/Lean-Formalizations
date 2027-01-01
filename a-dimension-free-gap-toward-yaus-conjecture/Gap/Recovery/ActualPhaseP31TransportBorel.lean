module
public import Gap.Recovery.ActualPhaseP31OscillatingSource
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
public import Gap.Core.Transfer.Measurable

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
variable {n:ℕ}{τ:Measure (Amb n)}[SFinite τ]
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

theorem moving_before_transport_borel {Y:ℝ→Amb n→E}
    (hY:Measurable (Function.uncurry Y)) {a l:ℝ→ℝ}(ha:Measurable a)(hl:Measurable l) :
    ∃ V:ℝ×Amb n→E,Measurable V ∧ ∀ t,a t≤l t→∀x,
      V (t,x)=∫v in a t..l t,∫y,kernel n v x y•Y t y∂τ :=by
  let F:((ℝ×Amb n)×ℝ)×Amb n→E:=fun z=>kernel n z.1.2 z.1.1.2 z.2 • Y z.1.1.1 z.2
  have hF:Measurable F:=(kernel_measurable measurable_fst.snd measurable_fst.fst.snd measurable_snd).smul
    (hY.comp (measurable_fst.fst.fst.prodMk measurable_snd))
  let G:(ℝ×Amb n)×ℝ→E:=fun z=>∫y,F (z,y)∂τ
  have hG:Measurable G:=hF.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨fun z=>∫v in Ioc (a z.1) (l z.1),G (z,v),
    short_variable_interval_measurable G hG (a∘Prod.fst) (l∘Prod.fst)
      (ha.comp measurable_fst) (hl.comp measurable_fst),?_⟩
  intro t ht x
  rw [intervalIntegral.integral_of_le ht]

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

theorem phaseP31OscillatingY_joint_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (i:ℕ)(hi:i∈P.indices) :
    Measurable (Function.uncurry (S.phaseP31OscillatingY φ i)) :=by
  have hA:=((I k).pair.2.1.continuous.measurable.comp measurable_snd :
    Measurable (fun z:ℝ×Amb (I k).dim=>(I k).A z.2))
  have hD:=S.phaseOscillatingD_joint_measurable hφ i hi
  have hV:Measurable (fun z:ℝ×Amb (I k).dim=>(I k).A z.2 (S.phaseOscillatingD φ i z.1 z.2)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp (hA.prodMk hD)
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    (((sphereBivectorCLM_continuous (I k).dim).measurable.comp measurable_snd).prodMk hV)

end ActualPhaseP18Data
end YauGap.Recovery
