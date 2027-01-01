module
public import Gap.Recovery.Section10.PhaseRoundBracketYoung
public import Gap.Recovery.Section10.PhaseSignedRowBracket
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
theorem phaseP32_chi_pair_bound (S:ActualPhaseP18Data P δ C hδ)
    {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)(hψ:ContDiff ℝ ∞ ψ)(hψB:∀v,|ψ v|≤1)
    {h G D:ℝ}(hh:0<h)(hG:0≤G)(hD:0≤D)(hC:0≤C)
    (hχD:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤D)
    (hV:recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal
      (r.s k*‖roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)‖^2))≤
        ENNReal.ofReal (G*h^(49/100:ℝ)))
    (hA:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*
      ⟪(I k).A x (roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x),
      roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t) x⟫_ℝ)∂weighted (I k).ρ)≤
        ENNReal.ofReal ((G+1)*h^(49/100:ℝ))):
    let u:=S.second.phaseP32ChiD ψ
    let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal |⟪(I k).A x (u i t x),v i t x⟫_ℝ|
      ∂weighted (I k).ρ)≤ENNReal.ofReal (((G+1+9*D^2*C)/2)*h^(49/200:ℝ))∧
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (r.s k*|⟪u i t x,v i t x⟫_ℝ|)
      ∂round (I k).dim)≤ENNReal.ofReal (((G+D^2*C)/2)*h^(49/200:ℝ)):=by
  intro u v
  let n:=(I k).dim
  let s:=r.s k
  let β:= (h^(49/200:ℝ))⁻¹
  have hPow:0<h^(49/200:ℝ):=Real.rpow_pos_of_pos hh _
  have hβ:0<β:=inv_pos.mpr hPow
  have hp:h^(49/100:ℝ)=(h^(49/200:ℝ))^2:=by rw [pow_two,←Real.rpow_add hh];congr 1;norm_num
  have hx:β*h^(49/100:ℝ)=h^(49/200:ℝ):=by rw [hp];unfold β;field_simp [hPow.ne']
  have hy:1/β=h^(49/200:ℝ):=by unfold β;rw [one_div,inv_inv]
  have hum i hi:Measurable (Function.uncurry (u i)):=(S.second.phaseP32_fields_borel hψ i hi).1
  obtain ⟨hχA,hχR⟩:=phaseP32_chi_budgets S hψB hD hχD
  have hSA:=phase_P30_bracket_young (I k).pair P.indices P.list.weight T S.second.enlargedValue u (fun i t x=>v i t x)
    S.second.enlarged_value_measurable hum (fun i hi t x=>(S.phaseEnlarged_bounds i hi t x).1)
    (fun i hi t x hz=>by
      by_contra hn
      have he:=S.second.phaseP32_chi_support ψ i t x hn
      linarith only [he,hz]) hβ
  have hRV:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal (s*‖v i t x‖^2)∂round n)≤
      ENNReal.ofReal (G*h^(49/100:ℝ)):=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight T (G:=fun i t=>ENNReal.ofReal (s*‖v i t‖^2)) ?_).trans hV
    intro i hi
    apply ae_of_all
    intro t
    dsimp only
    rw [hilbert_Lp_normSq,←integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (((Lp.memLp (v i t)).integrable_norm_pow (p:=2) (by norm_num)).const_mul s)
      (ae_of_all _ fun _=>mul_nonneg (r.scale_pos k).le (sq_nonneg _))]
  have hSR:=phase_round_bracket_young P.indices P.list.weight T (r.scale_pos k).le u (fun i t x=>v i t x) hum hβ
  refine ⟨hSA.trans ?_,hSR.trans ?_⟩
  · refine (add_le_add (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hχA)).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity:0≤β/2),←ENNReal.ofReal_mul (by positivity:0≤1/(2*β)),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show β/2*((G+1)*h^(49/100:ℝ))=(G+1)/2*(β*h^(49/100:ℝ)) by ring,
      show 1/(2*β)*(9*D^2*C)=9*D^2*C/2*(1/β) by ring,hx,hy]
    ring
  · refine (add_le_add (mul_le_mul' le_rfl hRV) (mul_le_mul' le_rfl hχR)).trans_eq ?_
    rw [←ENNReal.ofReal_mul (by positivity:0≤β/2),←ENNReal.ofReal_mul (by positivity:0≤1/(2*β)),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    rw [show β/2*(G*h^(49/100:ℝ))=G/2*(β*h^(49/100:ℝ)) by ring,
      show 1/(2*β)*(D^2*C)=D^2*C/2*(1/β) by ring,hx,hy]
    ring
end YauGap.Recovery
