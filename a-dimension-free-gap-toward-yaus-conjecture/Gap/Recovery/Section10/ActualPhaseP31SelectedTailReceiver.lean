module
public import Gap.Recovery.Section10.ActualPhaseP31ThreeGradientTail
public import Gap.Recovery.ActualPhaseP31SelectedCostData
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E Pang:ℝ}

set_option maxHeartbeats 2400000 in
theorem actual_phase_P31_tail_of_projection
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc phaseP31CommonProfile Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    (hj:2≤j)(hK:0<K)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    (X:∀k,P31SelectedCosts (Q.row k) (Q.wide k) Pg Pang)
    {C:ℝ}(hC:0≤C)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
    {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
    {δ:ℝ}(hδ:0<δ)(S:∀k,ActualPhaseP18Data (Q.row k) δ C hδ)
    (ℓ:ℕ)(hℓ:2≤ℓ)
    (hProjection:∃ K₀≥0,∀ᶠ k in atTop,∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,
      let l:=k+Q.offset;let P:=Q.row k
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (directionCost (zero_lt_two.trans_le (I l).dim_ge) (β*t) (I l).ρ (I l).A
          ((X k).W₀ i*commonScaleFactor (P.Q i) (phaseP31CommonProfile^2) t) x
          (phaseP31WedgeMarker (S k) ℓ q i t x))∂round (I l).dim)≤ENNReal.ofReal K₀):
    ∃ W≥0,∀ᶠ k in atTop,∀{h:ℝ}(hh:h∈Ioc 0 1)
      (Y:ActualPhaseP32BaseData (Q.row k) hφ.continuous.measurable hφB h),
      let l:=k+Q.offset
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
        (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*Y.unweightedWedgeCost (S k) ℓ i t x)∂round (I l).dim)≤ENNReal.ofReal W:=by
  obtain ⟨K₀,hK₀,hProj⟩:=hProjection
  obtain ⟨K₁,hK₁,hGrad⟩:=actual_phase_P31_three_gradients Q hZero hL hC ℓ (by omega)
  obtain ⟨H,hH,hTransport⟩:=actual_phase_P31_three_transport Q hZero hj hK hC hφ hφB hN hM hφD hφDD hδ ℓ hℓ
  obtain ⟨D₁,hD₁,hReceiver⟩:=actual_P31_three_marker_to_P32 j hj c hc hK
  let R:=(2*K₀+3072*restrictedCoeff 1 64*(1+residence (1/256) 64)*K₁)/(c j*(3/16:ℝ)^4)
  have hd:0<c j*(3/16:ℝ)^4:=mul_pos (hc j) (by norm_num)
  have hRes:=residence_nonneg (by norm_num:0<(1/256:ℝ)) (by norm_num:(1/256:ℝ)≤64)
  have hR:0≤R:=by unfold R restrictedCoeff;positivity
  let W:=12*(H+D₁*R)
  have hW:0≤W:=by unfold W;positivity
  let D₀:ℝ:=((16:ℝ)*Real.exp 2)*Real.exp 1920000*(2^52:ℝ)
  have hTc:Tendsto (fun k=>D₀*(T (k+Q.offset))^48) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul ((Q.hTL.comp (tendsto_add_atTop_nat Q.offset)).pow 48)
  have hTsmall:∀ᶠ k in atTop,D₀*(T (k+Q.offset))^48<1:=(tendsto_order.1 hTc).2 _ (by norm_num)
  refine ⟨W,hW,?_⟩
  filter_upwards [hProj,hTransport,hTsmall] with k hProjK hTrK hSmall
  intro h hh Y l
  let P:=Q.row k
  let S₀:=S k
  have hTU:∀i∈P.indices,2*T l≤(P.Q i).U:=fun i hi=>(le_trans (by linarith only [(Q.hT k).1]) (Q.wide k i hi).hU)
  have hPr:∀q:Fin 3,∀β∈Ioc (0:ℝ) 1,recoveryBracket P.indices P.list.weight (T l)
    (fun i t=>∫⁻x,ENNReal.ofReal (directionCost (zero_lt_two.trans_le (I l).dim_ge) (β*t) (I l).ρ (I l).A
      ((X k).W₀ i*actualPhaseCenterBump (P.Q i) t) x (phaseP31WedgeMarker S₀ ℓ q i t x))∂round (I l).dim)≤ENNReal.ofReal K₀:=by
    intro q β hβ
    exact hProjK q β hβ
  have he:=hReceiver I r p L Nmin (Q.hJ k) P hTU hSmall.le S₀ ℓ hφ hφB hh Y
    (X k).W₀ (fun i _=>(X k).hW₀ i) (fun i _=>(X k).hW i) (fun i _=>(X k).hLaw i)
    (Q.wide k) hK₀ hK₁ hH hPr (hGrad k hδ S₀).1 (hGrad k hδ S₀).2 (hTrK S₀ hh)
  refine he.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow:h^(49/100:ℝ)≤1:=Real.rpow_le_one hh.1.le hh.2 (by norm_num)
  unfold W
  change 12*(H+D₁*h^(49/100:ℝ)*R)≤12*(H+D₁*R)
  nlinarith only [mul_nonneg (mul_nonneg hD₁ hR) (sub_nonneg.mpr hpow)]
end YauGap.Recovery
