module
public import Gap.Recovery.Section10.ActualPhaseP30RemovedFisherBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}
set_option maxHeartbeats 1500000 in
theorem actual_phase_P30_removed_fisher_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E):
    ∃ C₀≥0,∀ ℓ>0,∀ ε>0,∀ᶠ k in atTop,∀ {δ C:ℝ}(hδ:0<δ)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {φ:ℝ→ℝ}{A:ℝ}(hA:0≤A)(hd:∀v,|deriv φ v|≤A)(hSupport:∀v,4 < |v|→deriv φ v=0),
      let l:=k+Q.offset;let P:=Q.row k
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>
        ∫⁻x,ENNReal.ofReal (weakFisherDensity (I l).A (S.second.enlargedValue i t)
          (S.second.phaseRemovedD φ ℓ i t) x)∂weighted (I l).ρ)≤
        ENNReal.ofReal (27*A^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*
          ENNReal.ofReal (C₀/ℓ+ε):=by
  obtain ⟨C₀,hC₀,h⟩:=actual_phase_P30_majorant_selected Q
  refine ⟨C₀,hC₀,?_⟩
  intro ℓ hℓ ε hε
  filter_upwards [h ℓ hℓ ε hε] with k hk
  intro δ C hδ S φ A hA hd hSupport l P
  let ν:=responseGradientLaw (I l).ρ (I l).A (r.s l) (r.a l)
  let U i : Set (Amb (I l).dim):={x | |P.list.f i x|≤4 ∧ ℓ<localizedMajorValue (r:=r) (p:=p) (k:=l) i x}
  let M i t:=ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
    (∫⁻x,(U i).indicator (fun x=>ENNReal.ofReal (S.second.F i (t,x))) x∂ν)
  let C':=ENNReal.ofReal (27*A^2)
  have hb:=hk hδ S
  change recoveryBracket P.indices P.list.weight (T l) M≤_ at hb
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=fun i t=>C'*M i t) ?_).trans ?_
  · intro i hi
    exact Eventually.of_forall fun t=>S.second.phaseRemovedD_fisher_row hA hd hSupport hℓ i hi t
  have hM(i:ℕ)(hi:i∈P.indices):Measurable (M i):=by
    have hU:MeasurableSet (U i):=by
      change MeasurableSet ({x | |P.list.f i x|≤(4:ℝ)}∩{x | ℓ<localizedMajorValue (r:=r) (p:=p) (k:=l) i x})
      exact (measurableSet_le (P.list.f_smooth i).continuous.abs.measurable measurable_const).inter
        (measurableSet_lt measurable_const (by
          change Measurable ((amplitudeLevel i)⁻¹ • (roundH2Value (recoverySelectedMajorant I r p l):Amb (I l).dim→ℝ))
          exact measurable_const.smul (Lp.stronglyMeasurable _).measurable))
    have hF:Measurable (fun z:ℝ×Amb (I l).dim=>(U i).indicator
        (fun x=>ENNReal.ofReal (S.second.F i (z.1,x))) z.2):=by
      have h:MeasurableSet ((Prod.snd:ℝ×Amb (I l).dim→Amb (I l).dim) ⁻¹' U i):=measurable_snd hU
      exact ((S.second.fields i hi).1.ennreal_ofReal.indicator h)
    let _ : IsFiniteMeasure ν:=responseGradientLaw_isFinite (by have:=(I l).dim_ge;omega)
      (I l).pair (r.scale_pos l).le (r.smooth l).2.1
    exact measurable_const.mul hF.lintegral_prod_right'
  have hScale:recoveryBracket P.indices P.list.weight (T l) (fun i t=>C'*M i t)=
    C'*recoveryBracket P.indices P.list.weight (T l) M:=by
    unfold recoveryBracket
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_const_mul _ (hM i hi)]
    ac_rfl
  rw [hScale,mul_assoc]
  exact mul_le_mul' le_rfl hb
end YauGap.Recovery
