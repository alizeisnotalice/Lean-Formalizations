module
public import Gap.Recovery.Section10.ActualPhaseP30MajorantTail
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 1200000 in
theorem actual_phase_P30_majorant_selected
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E):
    ∃ C₀≥0,∀ ℓ>0,∀ ε>0,∀ᶠ k in atTop,∀ {δ C:ℝ}(hδ:0<δ)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ),
      let l:=k+Q.offset;let P:=Q.row k
      let ν:=responseGradientLaw (I l).ρ (I l).A (r.s l) (r.a l)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>
        ENNReal.ofReal ((amplitudeLevel i)⁻¹^2)*
          (∫⁻x, ({x | |P.list.f i x|≤4 ∧ ℓ<
            ActualPhaseP18Data.localizedMajorValue (r:=r) (p:=p) (k:=l) i x}).indicator
            (fun x=>ENNReal.ofReal (S.second.F i (t,x))) x∂ν))≤
        (2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*ENNReal.ofReal (C₀/ℓ+ε):=by
  obtain ⟨C₀,hC₀,h⟩:=selected_phase_P30_majorant_exception I r p
  refine ⟨C₀,hC₀,?_⟩
  intro ℓ hℓ ε hε
  have hShift:Tendsto (fun k:ℕ=>k+Q.offset) atTop atTop:=
    tendsto_atTop_mono (fun k=>Nat.le_add_right k Q.offset) tendsto_id
  filter_upwards [hShift.eventually (h ℓ hℓ ε hε)] with k hk
  intro δ C hδ S l P ν
  obtain ⟨U,hU,hu,hCost⟩:=hk
  exact (S.second.majorant_tail_overlap ℓ hℓ U hU hu).trans (mul_le_mul' le_rfl hCost)

end YauGap.Recovery
