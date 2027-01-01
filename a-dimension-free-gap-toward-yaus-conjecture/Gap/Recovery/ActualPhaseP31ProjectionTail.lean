module
public import Gap.Recovery.ActualPhaseP31SelectedM21
public import Gap.Recovery.Section10.ActualPhaseP31WedgeThreeReceiver
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E Pang:ℝ}

set_option maxHeartbeats 3500000 in
theorem actual_phase_P31_projection_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc phaseP31CommonProfile Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    (hj:2≤j)(hK:0<K)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    (hPg:0≤Pg)(hPt:0≤Pt)(hPa:0≤Pang)
    (X:∀k,P31SelectedCosts (Q.row k) (Q.wide k) Pg Pang)
    {C δ:ℝ}(hC:0≤C){hδ:0<δ}(S:∀k,ActualPhaseP18Data (Q.row k) δ C hδ)
    (ℓ:ℕ)(hℓ:2≤ℓ):
    ∃ K₀≥0,∀ᶠ k in atTop,∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,
      let l:=k+Q.offset;let P:=Q.row k
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (directionCost (zero_lt_two.trans_le (I l).dim_ge) (β*t) (I l).ρ (I l).A
          ((X k).W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x
          (phaseP31WedgeMarker (S k) ℓ q i t x))∂round (I l).dim)≤ENNReal.ofReal K₀:=by
  obtain ⟨D₀,hD₀,hDeriv⟩:=phaseP31CommonProfile_requirements.2.2.2.2
  obtain ⟨D₁,hD₁,hTrace⟩:=actual_P31_selected_trace_uniform
  let Ctrace:=2*(transportConstant 64*(1+residence (1/256) 64)*P31FisherBudget D₀ Pg+D₁*Pang)
  let M:=max (1+1+(c j*(3/16:ℝ)^4)⁻¹+1/(c j*(3/16:ℝ)^4)) (max 2 (max (2/δ) (massConstant 64)))
  let H:=commonBandLength (1/256) 64
  let Kd:=4*M*Pt+8*M*H*72+4*M*massConstant 64*H*72+
        (2*M*(2+2*δ⁻¹)+6*M+4*δ⁻¹*M+8*M*δ⁻¹^2)*C+
        (8*M+M^2)*P31FisherBudget D₀ Pg+M*δ⁻¹*Pang+4*δ⁻¹*M^2*Ctrace
  let Kf:=P31FixedProjectionBound c L ℓ Pt D₀ Pg Pang Ctrace
  let K₀:=max 0 (max Kd Kf)
  refine ⟨K₀,le_max_left _ _,?_⟩
  let A₀:ℝ:=((64:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)
  have hTc:Tendsto (fun k=>A₀*(T (k+Q.offset))^48) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul ((Q.hTL.comp (tendsto_add_atTop_nat Q.offset)).pow 48)
  have hTsmall:∀ᶠ k in atTop,A₀*(T (k+Q.offset))^48<1:=(tendsto_order.1 hTc).2 _ (by norm_num)
  have hLate:∀ᶠ k in atTop,ℓ≤k+Q.offset:=eventually_atTop.2 ⟨ℓ,by intro k hk;omega⟩
  filter_upwards [hTsmall,hLate] with k htSmall hk
  intro q β hb l P
  have hT:(T l)≤1:=(Q.hT k).2.trans (by norm_num)
  have hJ:j∈Finset.Icc 2 l:=Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩
  have hL':ℓ∈Finset.Icc 2 l:=Finset.mem_Icc.mpr ⟨hℓ,hk⟩
  obtain ⟨Z,hZ⟩:=Q.tensors k β hb
  let ZZ i hi:=Z ⟨i,hi⟩
  have hTr:=hTrace (X k) hPg hPa hDeriv hT htSmall.le hb
  have hDy:=actual_P31_dynamic_projection (S k) (X k) hJ hK hT hPg hPa hC hb ZZ hPt hZ hDeriv hTr.1 hTr.2.1
  have hFx(sgn:Bool):=actual_P31_fixed_projection (X k) hT hPg hPa hb ZZ hPt hZ hD₀ hDeriv hTr.1 hTr.2.2 hL' (hZero k ℓ) (Q.hNorm k) hL sgn
  have hKd:Kd≤K₀:=(le_max_left _ _).trans (le_max_right _ _)
  have hKf:Kf≤K₀:=(le_max_right _ _).trans (le_max_right _ _)
  fin_cases q
  · exact hDy.trans (ENNReal.ofReal_le_ofReal hKd)
  · exact (hFx true).trans (ENNReal.ofReal_le_ofReal hKf)
  · exact (hFx false).trans (ENNReal.ofReal_le_ofReal hKf)
end YauGap.Recovery
