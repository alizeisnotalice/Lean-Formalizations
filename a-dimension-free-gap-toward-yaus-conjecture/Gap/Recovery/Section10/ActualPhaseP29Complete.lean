module
public import Gap.Recovery.Section10.ActualPhaseP29Scaled

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 1600000 in
theorem actual_phase_P29_complete
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N N':ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤N'),
      ∀ ε>0,∀ᶠ k in atTop,∀ {H h δ:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hδ:0<δ)(hδh:δ≤H^(49/100:ℝ))
      (hSmall:2*A*H^(49/100:ℝ)≤1)(S:ActualPhaseP18Data (Q.row k) δ C hδ),
      let l:=k+Q.offset;let P:=Q.row k;let τ:=weighted (I l).ρ;let s:=r.s l
      let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (s*‖F i t‖^2))≤
        ENNReal.ofReal (G*h^(49/100:ℝ)) ∧
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (S.second.enlargedValue i t x*⟪(I l).A x (F i t x),F i t x⟫_ℝ)∂τ)
        ≤ENNReal.ofReal (G*h^(49/100:ℝ))+ENNReal.ofReal ε:=by
  obtain ⟨A,hA,G₀,hG₀,hTail⟩:=actual_phase_P29_gradient_tail Q hj hK hC
  let M:ℝ:=36*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hM:0≤M:=by unfold M;positivity
  let C₁:=4*traceConstant 16*(c j*(1/4:ℝ)^4)⁻¹
  have hc₁:0≤C₁:=mul_nonneg (mul_nonneg (by norm_num) (traceConstant_nonneg (by norm_num))) (inv_nonneg.mpr (mul_nonneg (hc j).le (by norm_num)))
  let G:=G₀+C₁*M
  have hG:0≤G:=add_nonneg hG₀ (mul_nonneg hc₁ hM)
  refine ⟨A,hA,G,hG,?_⟩
  intro φ hφ hφB N N' hN hN' hφD hφDD ε hε
  filter_upwards [hTail hφ hφB hN hN' hφD hφDD ε hε] with k hk
  intro H h δ hH hh hδ hδh hSmall S l P τ s F
  have hs:0<s:=r.scale_pos l
  have hh₁:h∈Ioc 0 1:=⟨hh.1,hh.2.trans hH.2⟩
  have hmass:(P.list.mass)≤ENNReal.ofReal M:=by
    have hmass:=Q.boundedMass k
    have hx:0≤8*Real.log 8+Real.log ((2^52:ℝ)*8)/48:=by positivity
    rw [show (12:ℝ≥0∞)=ENNReal.ofReal 12 by norm_num,show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))] at hmass
    exact hmass.trans_eq (by congr 1;unfold M;ring)
  have hp:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  refine ⟨?_,?_⟩
  · have hV:=phaseScaledGraph_volume P (Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩) hK (Q.normal k)
      hφ.continuous.measurable hφB hh₁
    refine hV.trans ((mul_le_mul' le_rfl hmass).trans ?_)
    rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (traceConstant_nonneg (by norm_num))) hp) (inv_nonneg.mpr (mul_nonneg (hc j).le (by norm_num))))]
    apply ENNReal.ofReal_le_ofReal
    unfold G C₁
    nlinarith only [mul_nonneg hG₀ hp]
  · have hE:=phaseScaledGraph_weighted_cost S hφ.continuous.measurable hφB h
    rw [hE]
    refine (mul_le_mul' le_rfl (hk hH hh hδ hδh hSmall S)).trans ?_
    rw [mul_add,←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
    have h₁:s⁻¹^2*(G₀*s^2*h^(49/100:ℝ))=G₀*h^(49/100:ℝ):=by field_simp [hs.ne']
    have h₂:s⁻¹^2*(s^2*ε)=ε:=by field_simp [hs.ne']
    change ENNReal.ofReal (s⁻¹^2*(G₀*s^2*h^(49/100:ℝ)))+ENNReal.ofReal (s⁻¹^2*(s^2*ε))≤_
    rw [h₁,h₂]
    exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hc₁ hM)) hp)) le_rfl
end YauGap.Recovery
