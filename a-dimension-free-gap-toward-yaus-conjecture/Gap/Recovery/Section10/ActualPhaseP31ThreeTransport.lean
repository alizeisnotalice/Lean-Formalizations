module
public import Gap.Recovery.Section10.ActualPhaseP31ThreeToP32
public import Gap.Recovery.ActualPhaseP31TransportTail
public import Gap.Recovery.ActualPhaseP31MarkerDomains
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 2400000 in
theorem actual_phase_P31_three_transport
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
    {N M:ℝ}(hN:0≤N)(hM:0≤M)(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
    {δ:ℝ}(hδ:0<δ)(ℓ:ℕ)(hℓ:2≤ℓ):
    ∃ H≥0,∀ᶠ k in atTop,∀ (S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {b:ℝ}(hb:b∈Ioc 0 1),
      let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let s:=r.s l
      let U m i t x:=∫v in shortDyadicFraction b m*t..b*t,
        fixedSpaceHeat n v (killingCurrent (weakChargeCurrent (I l).ρ (I l).A (S.phaseOscillatingD φ i t))) x
      ∀q:Fin 3,∀m:ℕ,recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (s*‖phaseP31WedgeMarker S ℓ q i t x‖^2*‖s⁻¹ • U m i t x‖^2)∂round n)≤ENNReal.ofReal H:=by
  let a:=c j*(3/16:ℝ)^4
  let a₁:=c ℓ*((coefficientOrderParameters L ℓ).θ)^4
  let B:=baseMaskPointwiseBound ℓ
  let R:=1+(1:ℝ)+a⁻¹+1/a
  let R₁:=1+B+a₁⁻¹+B^2/a₁
  let d:=(coefficientOrderParameters L ℓ).ε/2
  have ha:0<a:=mul_pos (hc j) (by norm_num)
  have ha₁:0<a₁:=mul_pos (hc ℓ) (pow_pos (coefficientOrderParameters L ℓ).θ_pos _)
  have hR:0≤R:=by unfold R;positivity
  have hB:0≤B:=by unfold B baseMaskPointwiseBound;positivity
  have hR₁:0≤R₁:=by unfold R₁;positivity
  have hd:0<d:=half_pos (coefficientOrderParameters L ℓ).ε_pos
  obtain ⟨H₀,hH₀,hDyn⟩:=actual_phase_P31_transported_tail Q hj hK hC hφ hφB hN hM hφD hφDD hδ hR
  obtain ⟨H₁,hH₁,hFixed⟩:=actual_phase_P31_transported_tail Q hj hK hC hφ hφB hN hM hφD hφDD hd hR₁
  let H:=max H₀ H₁
  refine ⟨H,hH₀.trans (le_max_left _ _),?_⟩
  filter_upwards [hDyn,hFixed,eventually_ge_atTop ℓ] with k hDynK hFixedK hk
  intro S b hb l P n s U q m
  have hjJ:j∈Finset.Icc 2 l:=Finset.mem_Icc.mpr ⟨hj,Q.hJ k⟩
  have hℓJ:ℓ∈Finset.Icc 2 l:=Finset.mem_Icc.mpr ⟨hℓ,hk.trans (Nat.le_add_right _ _)⟩
  let a₀ (_:ℕ)(t:ℝ):=shortDyadicFraction b m*t
  have ha₀:∀i∈P.indices,∀t∈Ioc 0 (T l),0<a₀ i t∧a₀ i t≤b*t:=fun i hi t ht=>
    ⟨mul_pos (shortDyadicFraction_pos hb.1 m) ht.1,mul_le_mul_of_nonneg_right (shortDyadicFraction_le hb.1 m) ht.1.le⟩
  have ham:∀i∈P.indices,Measurable (a₀ i):=fun i _=>measurable_const.mul measurable_id
  have he₁:∀sgn:Bool,
      let G i (_:ℝ):=if sgn then (P.O.signedInput ℓ i).G else (P.O.tailInput ℓ i).G
      let F i:=if sgn then P.O.signedDomain ℓ i else P.O.tailDomain ℓ i
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (s*‖roundH2Gradient (F i) x‖^2*‖s⁻¹ • U m i t x‖^2)∂round n)≤ENNReal.ofReal H₁:=by
    intro sgn G F
    have hG:∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,|G i t x|≤R₁:=by
      intro i hi t ht
      have he:=actual_P31_fixed_marker_bounds hℓJ (hZero k ℓ) i hi sgn
      cases sgn <;> exact he.2.2.mono (fun x hx=>hx.1)
    have hG₂:∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,(G i t x)^2≤R₁*(P.Q i).weight x:=by
      intro i hi t ht
      have he:=actual_P31_fixed_marker_bounds hℓJ (hZero k ℓ) i hi sgn
      cases sgn <;> exact he.2.2.mono (fun x hx=>hx.2)
    have he:=hFixedK hδ S hb a₀ ha₀ ham G hG hG₂
    cases sgn
    · exact he
    · exact he
  fin_cases q
  · have hG:∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,|S.second.W i t x|≤R:=by
      intro i hi t ht
      exact (actual_P31_dynamic_marker_bounds S hjJ hK i hi ht).2.2.2.2.mono fun x hx=>hx.1
    have hG₂:∀i∈P.indices,∀t∈Ioc 0 (T l),∀ᵐx∂weighted (I l).ρ,(S.second.W i t x)^2≤R*(P.Q i).weight x:=by
      intro i hi t ht
      exact (actual_P31_dynamic_marker_bounds S hjJ hK i hi ht).2.2.2.2.mono fun x hx=>hx.2
    have he:=hDynK hδ S hb a₀ ha₀ ham S.second.W hG hG₂
    refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) ?_).trans (he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    intro i hi
    filter_upwards [] with t
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [(S.second.fields i hi).2.2.2.2.2.2.2 t |>.2.1] with x hx
    change ENNReal.ofReal (s*‖phaseP31WedgeMarker S ℓ 0 i t x‖^2*‖s⁻¹ • U m i t x‖^2)=_
    change roundH2Gradient (S.second.domain i t) x=S.second.G i (t,x) at hx
    simp [phaseP31WedgeMarker,←hx,a₀,U,s,ActualPhaseSecondMarkerData.domain]
    rfl
  · exact (show recoveryBracket P.indices P.list.weight (T l) _≤ENNReal.ofReal H₁ by
      simpa [phaseP31WedgeMarker] using he₁ true).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · exact (show recoveryBracket P.indices P.list.weight (T l) _≤ENNReal.ofReal H₁ by
      simpa [phaseP31WedgeMarker] using he₁ false).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
end YauGap.Recovery
