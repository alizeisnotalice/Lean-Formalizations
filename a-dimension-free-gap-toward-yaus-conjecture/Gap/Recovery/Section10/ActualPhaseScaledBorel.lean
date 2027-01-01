module
public import Gap.Recovery.Section10.ActualPhaseP29Scaled
public import Gap.Recovery.WeakRecoveryRepresentative
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
set_option maxHeartbeats 1200000 in
theorem phaseScaledGraph_borel_jets {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ)(i:ℕ):
    ∃ G:ℝ→Amb (I k).dim→Amb (I k).dim,∃ H:ℝ→Amb (I k).dim→End (I k).dim,
      Measurable (Function.uncurry G)∧Measurable (Function.uncurry H)∧
      (∀t,0≤h*t→G t=ᵐ[round (I k).dim] roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t))∧
      ∀t,0≤h*t→H t=ᵐ[round (I k).dim] roundH2Hess (phaseScaledGraph (P:=P) hφ hφB h i t):=by
  let n:=(I k).dim
  let s:=r.s k
  let F t x:=(I k).ρ x*phaseOscillating (P:=P) φ i t x
  have hF:Measurable (Function.uncurry F):=by
    have hAct:Measurable (activatedFactor K):=(risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp (activationWeight_smooth K).continuous.measurable
    exact ((I k).pair.1.continuous.measurable.comp measurable_snd).mul
      ((hAct.comp (P.ctx_measurable i)).mul (hφ.comp ((P.list.f_smooth i).continuous.measurable.comp measurable_snd)))
  have h₂(t:ℝ):MemLp (F t) 2 (round n):=selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t
  let ℓ t:=max (0:ℝ) (h*t)
  have hℓ:Measurable ℓ:=measurable_const.max (measurable_id.const_mul h)
  have hℓ₀:∀t,0≤ℓ t:=fun _=>le_max_left _ _
  obtain ⟨G,H,hG,hH,hGe,hHe⟩:=closedRecoveryPrimitive_borel_jets (zero_lt_two.trans_le (I k).dim_ge) hF h₂ hℓ hℓ₀
  have hGm:Measurable (fun z:ℝ×Amb n=>s⁻¹ • G z.1 z.2):=(((continuous_const (y:=s⁻¹)).smul (continuous_id (X:=Amb n))).measurable.comp hG)
  have hHm:Measurable (fun z:ℝ×Amb n=>s⁻¹ • H z.1 z.2):=(((continuous_const (y:=s⁻¹)).smul (continuous_id (X:=End n))).measurable.comp hH)
  have hEq(t:ℝ)(ht:0≤h*t):closedRecoveryPrimitive (zero_lt_two.trans_le (I k).dim_ge) (hℓ₀ t) (h₂ t)=
      phaseUnscaledGraph (P:=P) hφ hφB h i t:=by
    rw [phaseUnscaledGraph_pos hφ hφB ht i]
    unfold closedRecoveryPrimitive
    let U:=fun a:NNReal=>roundPrimitiveGraphMap (zero_lt_two.trans_le (I k).dim_ge) a.val_nonneg ((h₂ t).toLp (F t))
    change U ⟨ℓ t,hℓ₀ t⟩=U ⟨h*t,ht⟩
    exact congrArg U (NNReal.eq (max_eq_right ht))
  refine ⟨fun t x=>s⁻¹ • G t x,fun t x=>s⁻¹ • H t x,hGm,hHm,?_,?_⟩
  · intro t ht
    have he:=hGe t
    rw [hEq t ht] at he
    unfold phaseScaledGraph
    rw [map_smul]
    have hEq' : (fun x=>s⁻¹ • G t x)=ᵐ[round n] fun x=>s⁻¹ • roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t) x:=he.mono fun x hx=>congrArg (s⁻¹ • ·) hx
    refine hEq'.trans ?_
    filter_upwards [Lp.coeFn_smul (r.s k)⁻¹ (roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t))] with x hx
    exact hx.symm
  · intro t ht
    have he:=hHe t
    rw [hEq t ht] at he
    unfold phaseScaledGraph
    rw [map_smul]
    have hEq' : (fun x=>s⁻¹ • H t x)=ᵐ[round n] fun x=>s⁻¹ • roundH2Hess (phaseUnscaledGraph (P:=P) hφ hφB h i t) x:=he.mono fun x hx=>congrArg (s⁻¹ • ·) hx
    refine hEq'.trans ?_
    filter_upwards [Lp.coeFn_smul (r.s k)⁻¹ (roundH2Hess (phaseUnscaledGraph (P:=P) hφ hφB h i t))] with x hx
    exact hx.symm
end YauGap.Recovery
