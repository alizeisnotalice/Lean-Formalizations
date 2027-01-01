module
public import Gap.Angular.ShortDyadicPrimitive
public import Gap.Recovery.Section10.ActualPhaseP29NormalTail
public import Gap.Recovery.Section10.ActualPhaseMovingNormalBorel
public import Gap.Recovery.Section10.PhaseNormalBracketGeometric
public import Gap.Recovery.Section10.ActualPhaseOscillatingJet

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

theorem phaseOscillating_joint_measurable {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(i:ℕ):Measurable (Function.uncurry (phaseOscillating (P:=P) φ i)):=by
  have hA:Measurable (Function.uncurry (phaseActivation (P:=P) i)):=
    (risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
      ((activationWeight_smooth K).continuous.measurable.comp (P.ctx_measurable i))
  exact hA.mul (hφ.comp ((P.list.f_smooth i).continuous.measurable.comp measurable_snd))

set_option maxHeartbeats 2000000 in
theorem actual_phase_P29_normal_finite_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ᶠ k in atTop,
      ∀ {h δ:ℝ}(hh:h∈Ioc 0 1)(hδ:0<δ)(hδh:δ≤h^(49/100:ℝ))(hSmall:2*A*h^(49/100:ℝ)≤1)
      (S:ActualPhaseP18Data (Q.row k) δ C hδ)
      {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(m:ℕ),
      let l:=k+Q.offset;let n:=(I l).dim;let τ:=weighted (I l).ρ;let s:=r.s l
      let P:=Q.row k
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (S.second.enlargedValue i t x*roundBivectorStressQuad n (I l).A x
          (∑q∈Finset.range m,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
            normalScoreVector n τ (I l).A (phaseOscillating (P:=P) φ i t) v x))∂τ)
        ≤ENNReal.ofReal (G*s^2*h^(49/100:ℝ)):=by
  obtain ⟨A,hA,C₀,hC₀,hTail⟩:=actual_phase_P29_normal_annulus_tail Q hj hK hC
  let b:ℝ:=(1/2:ℝ)^(49/200:ℝ)
  have hb:0<b:=Real.rpow_pos_of_pos (by norm_num) _
  have hb₁:b<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let G:=C₀*((1-b)⁻¹)^2
  refine ⟨A,hA,G,by positivity,?_⟩
  filter_upwards [hTail] with k hk
  intro h δ hh hδ hδh hSmall S φ hφ hφB m l n τ s P
  let pair:=(I l).pair
  have hn:0<n:=zero_lt_two.trans_le (I l).dim_ge
  let V:=S.second.enlargedValue
  let g:=phaseOscillating (P:=P) φ
  let z i (_:ℝ) x:=φ (P.list.f i x)
  have hz:∀i t,Measurable (z i t):=fun i t=>hφ.comp (P.list.f_smooth i).continuous.measurable
  have hzB:∀i t x,|z i t x|≤1:=fun i t x=>hφB _
  have hV:∀i∈P.indices,Measurable (Function.uncurry (V i)):=S.second.enlarged_value_measurable
  have hV₀:∀i∈P.indices,∀t x,‖x‖=Real.sqrt n→0≤V i t x:=by
    intro i hi t x hx
    change 0≤activationEnlargement K (P.ctx i t x)+(S.second.F i (t,x))^2
    exact add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _)
  choose U hU hUE using fun (q i:ℕ)=>moving_phase_annulus_normal_borel hn pair
    (phaseOscillating_joint_measurable (P:=P) hφ i) (shortDyadicFraction_pos hh.1 q)
  let u q i t x:=U q i (t,x)
  have hu:∀q i,i∈P.indices→Measurable (Function.uncurry (u q i)):=fun q i _=>hU q i
  have hPow (q:ℕ):(shortDyadicFraction h q)^(49/100:ℝ)=h^(49/100:ℝ)*(b^2)^q:=by
    have hB:b^2=(1/2:ℝ)^(49/100:ℝ):=by
      unfold b
      rw [←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ))]
      norm_num
    have he:(b^2)^q=((1/2:ℝ)^q)^(49/100:ℝ):=by
      rw [hB,←Real.rpow_mul_natCast (by norm_num:0≤(1/2:ℝ)),mul_comm,
        Real.rpow_natCast_mul (by norm_num:0≤(1/2:ℝ))]
    rw [he]
    unfold shortDyadicFraction
    rw [Real.mul_rpow hh.1.le (pow_nonneg (by norm_num) _)]
  have hBin (q:ℕ):recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,
      ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I l).A x (u q i t x))∂τ)
      ≤ENNReal.ofReal (C₀*s^2*h^(49/100:ℝ))*ENNReal.ofReal ((b^2)^q):=by
    let β:=shortDyadicFraction h q
    have hβ:β∈Ioc 0 h:=⟨shortDyadicFraction_pos hh.1 q,shortDyadicFraction_le hh.1 q⟩
    have he:=hk hh hδ hδh hSmall S hβ z hz hzB
    rw [hPow q] at he
    have hh₀:0≤C₀*s^2*h^(49/100:ℝ):=mul_nonneg (mul_nonneg hC₀ (sq_nonneg s)) (Real.rpow_nonneg hh.1.le _)
    rw [←ENNReal.ofReal_mul hh₀]
    refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=fun i t=>∫⁻x,
      ENNReal.ofReal (V i t x*roundBivectorStressQuad n (I l).A x
        (∫v in β*t/2..β*t,normalScoreVector n τ (I l).A (fun y=>activatedFactor K (P.ctx i t y)*z i t y) v x))∂τ) ?_).trans ?_
    · intro i hi
      filter_upwards [Comparison.ae_time (T l)] with t ht
      apply le_of_eq
      apply lintegral_congr
      intro x
      rw [show u q i t x= _ from hUE q i t ht.1 x]
      rfl
    · exact he.trans_eq (by congr 1;ring)
  have he:=phase_normal_bracket_geometric hn pair P.indices P.list.weight (T l) u hu V hV hV₀ hb hb₁ hBin m
  refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=fun i t=>∫⁻x,ENNReal.ofReal
    (V i t x*roundBivectorStressQuad n (I l).A x (∑q∈Finset.range m,u q i t x))∂τ) ?_).trans ?_
  · intro i hi
    filter_upwards [Comparison.ae_time (T l)] with t ht
    apply le_of_eq
    apply lintegral_congr
    intro x
    simp_rw [show ∀q,u q i t x=(∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
      normalScoreVector n τ (I l).A (g i t) v x) from fun q=>hUE q i t ht.1 x]
    rfl
  · exact he.trans_eq (by rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sub_nonneg.mpr hb₁.le)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC₀ (sq_nonneg s)) (Real.rpow_nonneg hh.1.le _))];congr 1;unfold G;ring)
end YauGap.Recovery
