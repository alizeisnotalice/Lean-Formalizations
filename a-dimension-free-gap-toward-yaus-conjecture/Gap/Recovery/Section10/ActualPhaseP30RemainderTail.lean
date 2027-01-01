module
public import Gap.Recovery.Section10.ActualPhaseP30RemainderYoung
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
theorem actual_phase_P30_remainder_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ {φ₀ φ₁:ℝ→ℝ}(hφ₀:ContDiff ℝ ∞ φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
      {N N' M:ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ₀ v|≤N)(hφDD:∀v,|deriv (deriv φ₀) v|≤N')
      (hφ₁:ContDiff ℝ ∞ φ₁)(hφ₁B:∀v,|φ₁ v|≤1)(hM:0≤M)(hφ₁D:∀v,|deriv φ₁ v|≤M)
      {ℓ:ℝ}(hℓ:0<ℓ),
      ∃ R:ℝ≥0∞,R≠(⊤:ℝ≥0∞)∧∀ η>0,∀ᶠ k in atTop,
      ∀ {H h δ:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hδ:0<δ)(hδh:δ≤H^(49/100:ℝ))
      (hSmall:2*A*H^(49/100:ℝ)≤1)(S:ActualPhaseP18Data (Q.row k) δ C hδ),∀ ε>0,
      phaseRowEnergyBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B (S.localizedHD φ₁ ℓ) h≤
        ENNReal.ofReal (ε/2)*R+ENNReal.ofReal (9/(2*ε))*(ENNReal.ofReal (G*h^(49/100:ℝ))+ENNReal.ofReal η):=by
  obtain ⟨A,hA,G,hG,h29⟩:=actual_phase_P29_complete Q hj hK hC
  refine ⟨A,hA,G,hG,?_⟩
  intro φ₀ φ₁ hφ₀ hφ₀B N N' M hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D ℓ hℓ
  obtain ⟨D₀,hD₀,hD⟩:=selected_phase_localized_intrinsic hM hℓ hφ₁B hφ₁D
  let R:=ENNReal.ofReal D₀*(ENNReal.ofReal C+ENNReal.ofReal phaseExteriorOverlapBound*(ENNReal.ofReal V+4))
  have hR:R≠(⊤:ℝ≥0∞):=by unfold R;finiteness
  refine ⟨R,hR,?_⟩
  intro η hη
  filter_upwards [h29 hφ₀ hφ₀B hN hN' hφD hφDD η hη] with k hk
  intro H h δ hH hh hδ hδh hSmall S ε hε
  have hV:0≤V:=(sq_nonneg _).trans (Q.hM k)
  have hHD:=hD I r p L Nmin (Q.row k) S hV (Q.hNorm k) (Q.hM k) (S.localizedHD φ₁ ℓ) (by simp)
  refine (S.phaseLocalized_remainder_young hφ₀.continuous.measurable hφ₀B hφ₁ hℓ hε h).trans ?_
  exact add_le_add (mul_le_mul' le_rfl hHD) (mul_le_mul' le_rfl (hk hH hh hδ hδh hSmall S).2)
end YauGap.Recovery
