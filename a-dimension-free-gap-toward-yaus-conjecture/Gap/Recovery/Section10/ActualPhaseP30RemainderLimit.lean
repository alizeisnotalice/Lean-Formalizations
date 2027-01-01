module
public import Gap.Recovery.Section10.ActualPhaseP30RemainderTail
public import Gap.Recovery.Section10.PhaseIteratedConstant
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
theorem actual_phase_P30_remainder_limit
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    (S:∀ δ:ℝ,∀ hδ:0<δ,∀ k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ):
    ∃ A>0,∀ {φ₀ φ₁:ℝ→ℝ}(hφ₀:ContDiff ℝ ∞ φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
      {N N' M:ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ₀ v|≤N)(hφDD:∀v,|deriv (deriv φ₀) v|≤N')
      (hφ₁:ContDiff ℝ ∞ φ₁)(hφ₁B:∀v,|φ₁ v|≤1)(hM:0≤M)(hφ₁D:∀v,|deriv φ₁ v|≤M)
      {ℓ:ℝ}(hℓ:0<ℓ),∃ R:ℝ≥0∞,R≠(⊤:ℝ≥0∞)∧
      ∀ {H h:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hSmall:2*A*H^(49/100:ℝ)≤1),
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowEnergyBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ) h else 0)≤
      R*ENNReal.ofReal (h^(49/200:ℝ)):=by
  obtain ⟨A,hA,G,hG,hTail⟩:=actual_phase_P30_remainder_tail Q hj hK hC
  refine ⟨A,hA,?_⟩
  intro φ₀ φ₁ hφ₀ hφ₀B N N' M hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D ℓ hℓ
  obtain ⟨R,hR,hRem⟩:=hTail hφ₀ hφ₀B hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D hℓ
  let R':=R/2+ENNReal.ofReal (9*G/2)
  have hR':R'≠(⊤:ℝ≥0∞):=by unfold R';finiteness
  refine ⟨R',hR',?_⟩
  intro H h hH hh hSmall
  let F δ k:=if hδ:0<δ then phaseRowEnergyBracket (P:=Q.row k) hφ₀.continuous.measurable hφ₀B ((S δ hδ k).localizedHD φ₁ ℓ) h else 0
  let q:=h^(49/200:ℝ)
  have hq:0<q:=Real.rpow_pos_of_pos hh.1 _
  have hq2:q*q=h^(49/100:ℝ):=by unfold q;rw [←Real.rpow_add hh.1];congr 1;norm_num
  let g η:=ENNReal.ofReal (q/2)*R+ENNReal.ofReal (9/(2*q))*(ENNReal.ofReal (G*h^(49/100:ℝ))+ENNReal.ofReal η)
  have hg:Tendsto g (𝓝[Ioi (0:ℝ)] 0) (𝓝 (R'*ENNReal.ofReal q)):=by
    have hη:Tendsto (fun η:ℝ=>ENNReal.ofReal η) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal 0)):=
      ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
    have h0:Tendsto g (𝓝[Ioi (0:ℝ)] 0) (𝓝 (g 0)):=by
      unfold g
      exact tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hη) (Or.inr ENNReal.ofReal_ne_top))
    convert h0 using 2
    unfold g R'
    rw [ENNReal.ofReal_zero,add_zero,←hq2,←ENNReal.ofReal_mul (by positivity:0≤9/(2*q)),add_mul]
    have hF:9/(2*q)*(G*(q*q))=9*G/2*q:=by field_simp [hq.ne']
    rw [hF,ENNReal.ofReal_mul (by positivity : 0≤9*G/2)]
    congr 1
    rw [show ENNReal.ofReal (q/2)=ENNReal.ofReal q/2 by
      rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))];norm_num]
    rw [div_eq_mul_inv,div_eq_mul_inv];ac_rfl
  apply phase_iteratedUpper_remove_error (𝓝[Ioi (0:ℝ)] 0) F g _ ?_ hg
  intro η hη
  have hδSmall:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤H^(49/100:ℝ):=
    (eventually_le_nhds (Real.rpow_pos_of_pos hH.1 _)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hδSmall] with δ hδ hδH
  filter_upwards [hRem η hη] with k hk
  have hd:0<δ:=hδ
  unfold F
  rw [dif_pos hd]
  exact hk hH hh hd hδH hSmall (S δ hd k) q hq
end YauGap.Recovery
