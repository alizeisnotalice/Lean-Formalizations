module
public import Gap.Recovery.ActualPhaseP31ProjectionTail
public import Gap.Recovery.Section10.ActualPhaseP31SelectedTailReceiver
public import Gap.Recovery.Section10.ActualPhaseM28Conditional
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Limit InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E Pang:ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_phase_M28_complete
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc phaseP31CommonProfile Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    (hj:2≤j)(hK:0<K)(hV:0≤V)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    (hPg:0≤Pg)(hPt:0≤Pt)(hPv:0≤Pv)(hPa:0≤Pang)
    (X:∀k,P31SelectedCosts (Q.row k) (Q.wide k) Pg Pang)
    (hAngle:∀k,∀ε∈Ioc (0:ℝ) (1/2),∀W:ℕ→Amb (I (k+Q.offset)).dim→ℝ,
      (∀i,Charge (W i))→(∀i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
      (∀i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset))):
    ∃ G≥0,∀ d>0,∀ h∈Ioc (0:ℝ) (1/2),
      limsup (fun k=>(Q.row k).list.displacement d h) atTop≤ENNReal.ofReal (G*h^(49/200:ℝ)):=by
  obtain ⟨C,hC,hS⟩:=actual_phase_P18_selected_tail Q hj hK hV hPg hPv hL
  let S (δ:ℝ)(hδ:0<δ)(k:ℕ):ActualPhaseP18Data (Q.row k) δ C hδ:=Classical.choice (hS k δ hδ)
  let N₀(k:ℕ):PhaseNormalSampling (I (k+Q.offset)).A:=Classical.choice (exists_phase_normal_sampling
    (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (I (k+Q.offset)).pair)
  apply actual_phase_M28_of_original_P31 Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀ S
  intro φ hφ hφB N M hN hM hφD hφDD h hh
  apply Eventually.of_forall
  intro δ hδ Y ℓ hℓ
  have hProj:=actual_phase_P31_projection_tail Q hZero hj hK hL hPg hPt hPa X hC (S δ hδ) ℓ hℓ
  obtain ⟨W,hW,hTail⟩:=actual_phase_P31_tail_of_projection Q hZero hj hK hL X hC hφ hφB hN hM hφD hφDD hδ (S δ hδ) ℓ hℓ hProj
  exact ⟨W,hW,hTail.mono fun k hk=>hk hh (Y k)⟩
end YauGap.Recovery
