module

public import Gap.Angular.CommonShortNormalTimeBound

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct
open scoped TensorProduct InnerProductSpace Topology YauGap.Moving

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

/-- Integrating a jointly Borel vector field over a moving interval is
Borel, even when the interval varies with every other parameter. -/
theorem short_variable_interval_measurable {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (G:X×ℝ→E) (hG:Measurable G) (a b:X→ℝ) (ha:Measurable a) (hb:Measurable b):
    Measurable (fun x:X=>∫ l in Ioc (a x) (b x),G (x,l)):=by
  let D:Set (X×ℝ):={q | a q.1<q.2 ∧ q.2≤b q.1}
  have hmD:MeasurableSet D:=(measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (hb.comp measurable_fst))
  have hM:Measurable (fun x:X=>∫l,D.indicator G (x,l)):=(hG.indicator hmD).stronglyMeasurable.integral_prod_right'.measurable
  convert hM using 1
  funext x
  rw [←integral_indicator measurableSet_Ioc]
  rfl

set_option maxHeartbeats 1600000 in
theorem short_projected_bin_measurable {Y E:Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N:ℝ×Y→E) (hN:Measurable N) (η:ℝ) :
    Measurable (fun q:ℝ×Y×E=>∫l in Ioc (η*q.1/2) (η*q.1),lineComplement q.2.2 (N (l,q.2.1))) := by
  let X:=ℝ×Y×E
  let G (q:X×ℝ):=lineComplement q.1.2.2 (N (q.2,q.1.2.1))
  have hArg:Measurable (fun q:X×ℝ=>(q.1.2.2,N (q.2,q.1.2.1))) :=
    measurable_fst.snd.snd.prodMk (hN.comp (measurable_snd.prodMk measurable_fst.snd.fst))
  have hmG:Measurable G:=lineComplement_eval_continuous.measurable.comp hArg
  let a:X→ℝ:=fun q=>η*q.1/2
  let b:X→ℝ:=fun q=>η*q.1
  have ha:Measurable a:=(measurable_const.mul measurable_fst).div_const _
  have hb:Measurable b:=measurable_const.mul measurable_fst
  exact short_variable_interval_measurable G hmG a b ha hb

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1200000 in
theorem common_short_normal_bin_borel (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {η : ℝ} (hη : 0<η) :
    ∃ N : MovingLinePoint n → Amb n ⊗[ℝ] Amb n, Measurable N ∧
      ∀ t >0,∀ x e,N (t,x,e)=∫ l in Ioc (η*t/2) (η*t),lineComplement e (normalScoreVector n (weighted ρ) A Q.weight l x) := by
  have hWi : Integrable Q.weight (weighted ρ):=commonWeight_integrable Q hs.le
  have hw : AEMeasurable Q.weight (weighted ρ):=hWi.aemeasurable
  obtain ⟨_,N,hN,hNE⟩:=weak_moving_scores_measurable hn pair (W:=Q.weight) hw
  let B:MovingLinePoint n→Amb n ⊗[ℝ] Amb n:=fun q=>∫l in Ioc (η*q.1/2) (η*q.1),lineComplement q.2.2 (N (l,q.2.1))
  have hB:Measurable B:=short_projected_bin_measurable N hN η
  refine ⟨B,hB,?_⟩
  intro t ht x e
  change (∫ l in Ioc (η*t/2) (η*t),lineComplement e (N (l,x)))=_
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc (η*t/2) (η*t)) measurableSet_Ioc] with l hl
  exact congrArg (lineComplement e) (hNE l ((half_pos (mul_pos hη ht)).trans hl.1) x)

end YauGap.Geometry
