module
public import Gap.Recovery.ActualPhaseP31OscillatingSource
public import Gap.Recovery.ActualPhaseP31AnnulusTraceTime

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace TensorProduct
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}
namespace ActualPhaseP18Data
variable (S:ActualPhaseP18Data P δ C hδ)

set_option maxHeartbeats 1400000 in
theorem phaseP31Oscillating_source_sum
    (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,|φ x|≤1)
    {N R:ℝ}(hN:0≤N)(hR:0≤R)(hφD:∀x,|deriv φ x|≤N)
    (hRamp:∀w,|deriv (risingCutoff (1/3) (2/3)) w|≤R) :
    let v:=c j*(1/4:ℝ)^4
    let U:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    (∑ i∈P.indices,P.list.weight i*sourceCost (P.Q i) T (S.phaseP31OscillatingY φ i))≤
      ENNReal.ofReal (2*R^2/v)*ENNReal.ofReal C+ENNReal.ofReal (2*N^2/v)*ENNReal.ofReal (U*4) := by
  intro v U
  let τ:=weighted (I k).ρ
  let _ : IsProbabilityMeasure τ := (I k).pair.2.2.1.1
  let n:=(I k).dim
  let A:=(I k).A
  let X i t:=∫⁻x,ENNReal.ofReal ⟪A x (S.wJets.d i t x),S.wJets.d i t x⟫_ℝ∂τ
  let Y i t:=∫⁻x in P.phaseSupportBand i t,ENNReal.ofReal ⟪A x (gradS (P.list.f i) x),gradS (P.list.f i) x⟫_ℝ∂τ
  let a:=ENNReal.ofReal (2*R^2/v)
  let b:=ENNReal.ofReal (2*N^2/v)
  have hAm:Measurable (fun q:ℝ×Amb n=>A q.2):=(I k).pair.2.1.continuous.measurable.comp measurable_snd
  have hX(i:ℕ)(hi:i∈P.indices):Measurable (X i):=
    (((continuous_fst.clm_apply continuous_snd).measurable.comp (hAm.prodMk (S.wJets.hdm i hi))).inner
      (S.wJets.hdm i hi)).ennreal_ofReal.lintegral_prod_right'
  have hY(i:ℕ)(hi:i∈P.indices):Measurable (Y i):=by
    let F:ℝ×Amb n→ℝ≥0∞:=fun q=>ENNReal.ofReal ⟪A q.2 (gradS (P.list.f i) q.2),gradS (P.list.f i) q.2⟫_ℝ
    have hF:Measurable F:=(((continuous_fst.clm_apply continuous_snd).measurable.comp
      (hAm.prodMk ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd))).inner
      ((contDiff_gradS (P.list.f_smooth i)).continuous.measurable.comp measurable_snd)).ennreal_ofReal
    have hE:MeasurableSet {q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}:=by
      have hV:Measurable (fun q:ℝ×Amb n=>(P.Q i).scale q.1 q.2):=(P.Q i).scale_joint_measurable (r.scale_pos k).le
      exact (measurableSet_Icc.preimage (((r.smooth k).2.1.continuous.measurable.div_const _).comp measurable_snd)).inter
        ((measurableSet_Icc (a:=(1/8:ℝ)*r.s k) (b:=16*r.s k)).preimage hV)
    have hI:Measurable (fun t:ℝ=>∫⁻x,{q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}.indicator F (t,x)∂τ):=(hF.indicator hE).lintegral_prod_right'
    have he:Y i=(fun t=>∫⁻x,{q:ℝ×Amb n|q.2∈P.phaseSupportBand i q.1}.indicator F (t,x)∂τ):=by
      funext t
      change (∫⁻x in P.phaseSupportBand i t,F (t,x)∂τ)=_
      rw [←lintegral_indicator (P.phaseSupportBand_measurable i t)]
      rfl
    rw [he];exact hI
  have hXB:recoveryBracket P.indices P.list.weight T X≤ENNReal.ofReal C:=by
    apply le_trans _ S.combinedBudget
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (F:=X) (G:=S.wJets.formCost) ?_).trans ?_
    · intro i hi;filter_upwards [] with t
      exact le_add_of_nonneg_left bot_le
    · exact (le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)))
  change recoveryBracket P.indices P.list.weight T
    (fun i t=>∫⁻x,‖S.phaseP31OscillatingY φ i t x‖ₑ^2/ENNReal.ofReal ((P.Q i).weight x)∂τ)≤_
  refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>a*X i t+b*Y i t) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time T] with t ht
    exact (S.phaseP31Oscillating_source_bound hj hK hφ hφB hN hR hφD hRamp i hi).2.2 t ht
  · rw [recoveryBracket_add _ _ _ (F:=fun i t=>a*X i t) (G:=fun i t=>b*Y i t)
      (fun i hi=>(hX i hi).const_mul _),recoveryBracket_const_mul _ _ _ hX,recoveryBracket_const_mul _ _ _ hY]
    exact add_le_add (mul_le_mul' le_rfl hXB)
      (mul_le_mul' le_rfl (by rw [ENNReal.ofReal_mul (show 0≤U from by unfold U; positivity)]; exact P.phase_amplitude_intrinsic_occupied hTU hNorm))

set_option maxHeartbeats 1500000 in
theorem phaseP31Oscillating_annulus_trace_sum
    (hj:j∈Finset.Icc 2 J)(hK:0<K)
    (hTU:∀i∈P.indices,2*T≤(P.Q i).U)
    (hNorm:(graphClipNorm (p k) (I k).pair (r.s k)
      (smoothGraphMap (I k).dim ⟨r.a k,(r.smooth k).2.1⟩))^2≤4)
    (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀x,|φ x|≤1)
    {N R:ℝ}(hN:0≤N)(hR:0≤R)(hφD:∀x,|deriv φ x|≤N)
    (hRamp:∀w,|deriv (risingCutoff (1/3) (2/3)) w|≤R)
    {b:ℝ}(hb:b∈Ioc 0 1)(a:ℕ→ℝ→ℝ)(ha:∀i∈P.indices,∀t∈Ioc 0 T,0<a i t∧a i t≤b*t) :
    let n:=(I k).dim;let s:=r.s k;let τ:=weighted (I k).ρ
    let v:=c j*(1/4:ℝ)^4
    let U:=3*(8*Real.log 128+Real.log ((2^52:ℝ)*128)/48)
    (∑i∈P.indices,P.list.weight i*(∫⁻ t,∫⁻ x,
        ‖s⁻¹ • (∫ z in a i t..b*t,∫ y,kernel n z x y • S.phaseP31OscillatingY φ i t y∂τ)‖ₑ^2
          ∂(P.Q i).law∂logTime T))≤
      ENNReal.ofReal (transportConstant 16*b^(2*Comparison.gainExponent))*
        (ENNReal.ofReal (2*R^2/v)*ENNReal.ofReal C+ENNReal.ofReal (2*N^2/v)*ENNReal.ofReal (U*4)) := by
  intro n s τ v U
  let X i:=sourceCost (P.Q i) T (S.phaseP31OscillatingY φ i)
  let D:=ENNReal.ofReal (transportConstant 16*b^(2*Comparison.gainExponent))
  have hSum:=S.phaseP31Oscillating_source_sum hj hK hTU hNorm hφ hφB hN hR hφD hRamp
  have hF : (ENNReal.ofReal (2*R^2/v)*ENNReal.ofReal C+ENNReal.ofReal (2*N^2/v)*ENNReal.ofReal (U*4))≠⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hRow i (hi:i∈P.indices):X i≠⊤:=by
    have hM:P.list.weight i*X i≤_:=Finset.single_le_sum (f:=fun i=>P.list.weight i*X i) (fun _ _=>bot_le) hi
    have hN: P.list.weight i*X i≠⊤:=ne_top_of_le_ne_top hF (hM.trans hSum)
    intro ht
    have hW:P.list.weight i≠0:=by
      change ENNReal.ofReal (amplitudeLevel i)^2≠0
      exact pow_ne_zero _ ((ENNReal.ofReal_pos.mpr (amplitudeLevel_pos i)).ne')
    exact hN (by rw [ht,ENNReal.mul_top hW])
  refine (Finset.sum_le_sum (g:=fun i=>P.list.weight i*(D*X i)) fun i hi=>mul_le_mul' le_rfl ?_).trans ?_
  · have h:=S.phaseP31Oscillating_source_bound hj hK hφ hφB hN hR hφD hRamp i hi
    exact actual_M20_before_annulus_trace (IN i hi) hb h.1 h.2.1 (hRow i hi) (a i) (ha i hi)
  · calc
      _ = D*(∑i∈P.indices,P.list.weight i*X i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl hSum

end ActualPhaseP18Data
end YauGap.Recovery
