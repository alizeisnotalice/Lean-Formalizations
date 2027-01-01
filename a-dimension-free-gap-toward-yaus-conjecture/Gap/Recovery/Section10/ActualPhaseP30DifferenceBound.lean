module
public import Gap.Recovery.Section10.ActualPhaseP30CombinedBudget
public import Gap.Recovery.Section10.ActualPhaseP30ChiActualBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}
set_option maxHeartbeats 2200000 in
theorem actual_phase_P30_difference_bound
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∃ Cχ≥0,∃ Cθ≥0,∃ C₀≥0,
      ∀ {φ₀ φ₁:ℝ→ℝ}(hφ₀:ContDiff ℝ ∞ φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
      {N N' M:ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ₀ v|≤N)(hφDD:∀v,|deriv (deriv φ₀) v|≤N')
      (hφ₁:ContDiff ℝ ∞ φ₁)(hφ₁B:∀v,|φ₁ v|≤1)(hM:0≤M)(hφ₁D:∀v,|deriv φ₁ v|≤M)
      (hSupp:∀v,4 < |v|→deriv φ₁ v=0),∀ ℓ>0,∀ ε>0,∀ᶠ k in atTop,
      ∀ {H h δ:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hδ:0<δ)(hδh:δ≤H^(49/100:ℝ))
      (hSmall:2*A*H^(49/100:ℝ)≤1)(S:ActualPhaseP18Data (Q.row k) δ C hδ),∀ β>0,
      let l:=k+Q.offset;let P:=Q.row k
      let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ₀.continuous.measurable hφ₀B h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        |⟪(I l).A x (S.second.displacementMarkerGradient φ₁ i t x-S.localizedHD φ₁ ℓ i t x),F i t x⟫_ℝ|∂weighted (I l).ρ)≤
        ENNReal.ofReal (β/2)*(ENNReal.ofReal (G*h^(49/100:ℝ))+ENNReal.ofReal ε)+
        ENNReal.ofReal (1/(2*β))*3*(ENNReal.ofReal Cχ+ENNReal.ofReal (Cθ/ℓ^2)+
           ENNReal.ofReal (27*M^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*ENNReal.ofReal (C₀/ℓ+ε)):=by
  obtain ⟨A,hA,G,hG,h29⟩:=actual_phase_P29_complete Q hj hK hC
  obtain ⟨Dχ,hDχ,hDχBound⟩:=risingCutoff_deriv_bound (by norm_num:(1/3:ℝ)<2/3)
  obtain ⟨Cθ,hCθ,hθ⟩:=actual_phase_P30_theta_fisher_tail Q
  obtain ⟨C₀,hC₀,h₀⟩:=actual_phase_P30_removed_fisher_tail Q
  let Cχ:=9*Dχ^2*C
  refine ⟨A,hA,G,hG,Cχ,by unfold Cχ;positivity,Cθ,hCθ,C₀,hC₀,?_⟩
  intro φ₀ φ₁ hφ₀ hφ₀B N N' M hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D hSupp ℓ hℓ ε hε
  filter_upwards [h29 hφ₀ hφ₀B hN hN' hφD hφDD ε hε,hθ,h₀ ℓ hℓ ε hε] with k h29k hθk h₀k
  intro H h δ hH hh hδ hδh hSmall S β hβ l P F
  let U:=S.second.phaseDifferenceD φ₁ ℓ
  have he (i:ℕ)(t:ℝ)(x:Amb (I l).dim):
      S.second.displacementMarkerGradient φ₁ i t x-S.localizedHD φ₁ ℓ i t x=U i t x:=
    S.phase_P30_derivative_difference hφ₁ ℓ i t x
  simp_rw [he]
  have hb:=phase_P30_bracket_young (I l).pair P.indices P.list.weight (T l)
    S.second.enlargedValue U (fun i t x=>F i t x) S.second.enlarged_value_measurable
    (S.second.phaseDifferenceD_measurable hφ₁ ℓ)
    (fun i hi t x=>(S.phaseEnlarged_bounds i hi t x).1)
    (fun i hi t x=>S.second.phaseDifferenceD_zero ℓ i t x) hβ
  refine hb.trans ?_
  have h29' :=(h29k hH hh hδ hδh hSmall S).2
  have hχ' :=(S.second.phaseChiD_fisher_le_marker hφ₁B (ℓ:=ℓ) hDχBound).trans (mul_le_mul' le_rfl S.phaseP18_actual_stress_budget)
  change S.second.phaseFisherBracket (S.second.phaseChiD φ₁ ℓ)≤_ at hχ'
  rw [←ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg Dχ))] at hχ'
  have hθ' :=hθk ℓ hℓ hδ S hφ₁B
  have h₀' :=h₀k hδ S hM hφ₁D hSupp
  have hF:=S.second.phaseDifferenceD_fisher_budget hφ₁ ℓ
  change S.second.phaseFisherBracket (S.second.phaseThetaD φ₁ ℓ)≤_ at hθ'
  change S.second.phaseFisherBracket (S.second.phaseRemovedD φ₁ ℓ)≤_ at h₀'
  have hSum:=hF.trans (mul_le_mul' le_rfl (add_le_add (add_le_add hχ' hθ') h₀'))
  rw [mul_assoc]
  exact add_le_add (mul_le_mul' le_rfl h29') (mul_le_mul' le_rfl hSum)
end YauGap.Recovery
