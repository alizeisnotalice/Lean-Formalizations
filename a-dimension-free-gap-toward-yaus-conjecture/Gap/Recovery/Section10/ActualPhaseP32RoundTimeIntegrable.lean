module
public import Gap.Recovery.Section10.ActualPhaseP32Aggregate
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}

set_option maxHeartbeats 1600000 in
theorem phase_round_time_integrable {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)
    (u:ℕ→ℝ→Amb (I k).dim→Amb (I k).dim)
    (hu:∀i∈P.indices,Measurable (Function.uncurry (u i)))
    {h:ℝ}(hh:0≤h)
    (hU:recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (r.s k*‖u i t x‖^2)∂round (I k).dim)<⊤)
    (hV:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
      (r.s k*‖roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)‖^2))<⊤):
    ∀i∈P.indices, Integrable (fun t=>r.s k*(∫x,⟪u i t x,roundH2Gradient
      (phaseScaledGraph (P:=P) hφ hφB h i t) x⟫_ℝ∂round (I k).dim)) (logTime T):=by
  let n:=(I k).dim
  let s:=r.s k
  let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
  let F i t:=s*(∫x,⟪u i t x,v i t x⟫_ℝ∂round n)
  let m i:=(amplitudeLevel i)^2
  have hWeight:P.list.weight=(fun i=>ENNReal.ofReal (m i)):=by
    funext i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  have hFm (i:ℕ)(hi:i∈P.indices):AEMeasurable (F i) (logTime T):=by
    obtain ⟨G,H,hG,hH,hGe,hHe⟩:=phaseScaledGraph_borel_jets (P:=P) hφ hφB h i
    let F' t:=s*(∫x,⟪u i t x,G t x⟫_ℝ∂round n)
    have hF':Measurable F':=((hu i hi).inner hG).stronglyMeasurable.integral_prod_right'.measurable.const_mul s
    refine hF'.aemeasurable.congr ?_
    filter_upwards [logTime_ae_pos T] with t ht
    unfold F' F
    congr 1
    apply integral_congr_ae
    filter_upwards [hGe t (mul_nonneg hh ht.le)] with x hx
    rw [hx]
  have hRV:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (s*‖v i t x‖^2)∂round n)<⊤:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal (s*‖v i t‖^2)) ?_).trans_lt hV
    intro i hi
    apply ae_of_all
    intro t
    dsimp only
    rw [hilbert_Lp_normSq,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp (v i t)).integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
      (ae_of_all _ fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
  have hYoung:=phase_round_bracket_young P.indices P.list.weight T (r.scale_pos k).le u (fun i t x=>v i t x) hu (β:=1) zero_lt_one
  have hB:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal |F i t|)<⊤:=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T ?_).trans_lt
      (hYoung.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hRV,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU⟩))
    intro i hi
    apply ae_of_all
    intro t
    unfold F
    dsimp only
    rw [←integral_const_mul]
    refine (phase_signed_lintegral_abs (round n) _).trans ?_
    apply lintegral_mono
    intro x
    dsimp only
    rw [abs_mul,abs_of_nonneg (r.scale_pos k).le]
  exact phase_row_integrable_of_bracket P.indices m (fun i _=>sq_pos_of_pos (amplitudeLevel_pos i)) T F hFm (by rw [←hWeight];exact hB)
end YauGap.Recovery
