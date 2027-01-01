module
public import Gap.Recovery.Section10.ActualPhaseP29FiniteBound
public import Gap.Recovery.Section10.PhaseDyadicGradientLimit
public import Gap.Recovery.Section10.PhaseBracketFatou
public import Gap.Recovery.Section10.ActualPhaseP29NormalFiniteUniform

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

def phaseUnscaledGraph {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ)(i:ℕ)(t:ℝ):RoundDomain (I k).dim:=
  if ht:0≤h*t then roundPrimitiveGraphMap (zero_lt_two.trans_le (I k).dim_ge) ht
    ((selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).toLp _) else 0

theorem phaseUnscaledGraph_pos {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1){h t:ℝ}(ht:0≤h*t)(i:ℕ):
    phaseUnscaledGraph (P:=P) hφ hφB h i t=
      roundPrimitiveGraphMap (zero_lt_two.trans_le (I k).dim_ge) ht
        ((selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).toLp _):=dif_pos ht

set_option maxHeartbeats 2600000 in
theorem actual_phase_P29_gradient_tail
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C):
    ∃ A>0,∃ G≥0,∀ {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)
      {N N':ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤N'),
      ∀ ε>0,∀ᶠ k in atTop,∀ {H h δ:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hδ:0<δ)(hδh:δ≤H^(49/100:ℝ))
      (hSmall:2*A*H^(49/100:ℝ)≤1)(S:ActualPhaseP18Data (Q.row k) δ C hδ),
      let l:=k+Q.offset;let P:=Q.row k;let n:=(I l).dim;let τ:=weighted (I l).ρ;let s:=r.s l
      let U i t:=roundH2Gradient (phaseUnscaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        (S.second.enlargedValue i t x*⟪(I l).A x (U i t x),U i t x⟫_ℝ)∂τ)
        ≤ENNReal.ofReal (G*s^2*h^(49/100:ℝ))+ENNReal.ofReal (s^2*ε):=by
  obtain ⟨A,hA,G₀,hG₀,hNormal⟩:=actual_phase_P29_normal_finite_tail_uniform Q hj hK hC
  obtain ⟨G₁,hG₁,M,hM,hTransport⟩:=actual_phase_P29_transport_tail Q hj hK hC
  let G:=2*(G₀+G₁*M)
  have hG:0≤G:=by unfold G;positivity
  refine ⟨A,hA,G,hG,?_⟩
  intro φ hφ hφB N N' hN hN' hφD hφDD ε hε
  let e:=ε/(2*G₁)
  have he:0<e:=div_pos hε (by positivity)
  filter_upwards [hNormal,hTransport hφ hφB hN hN' hφD hφDD e he] with k hNorm hTrans
  intro H h δ hH hh hδ hδh hSmall S l P τ s U
  let n:=(I l).dim
  have hs:0<s:=r.scale_pos l
  have hn:0<n:=zero_lt_two.trans_le (I l).dim_ge
  have hδ₁:δ≤1:=hδh.trans (Real.rpow_le_one hH.1.le hH.2 (by norm_num))
  let V:=S.second.enlargedValue
  let g:=phaseOscillating (P:=P) φ
  let F m i t:=∫⁻x,ENNReal.ofReal (V i t x*
    ⟪(I l).A x (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel n) v (fun z=>(I l).ρ z*g i t z) y) x),
      gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
        heatApply (kernel n) v (fun z=>(I l).ρ z*g i t z) y) x⟫_ℝ)∂τ
  let Hcost i t:=∫⁻x,ENNReal.ofReal (V i t x*⟪(I l).A x (U i t x),U i t x⟫_ℝ)∂τ
  have hB(m:ℕ):recoveryBracket P.indices P.list.weight (T l) (F m)≤
      ENNReal.ofReal (G*s^2*h^(49/100:ℝ))+ENNReal.ofReal (s^2*ε):=by
    have h₀:=S.phase_finite_gradient_bracket_split hφ hh.1 m
    have h₁:=hNorm hH hh hδ hδh hSmall S hφ.continuous.measurable hφB m
    have h₂:=hTrans hδ hδ₁ S ⟨hh.1,hh.2.trans hH.2⟩ (fun _ t=>shortDyadicFraction h m*t)
      (fun i hi t ht=>⟨mul_pos (shortDyadicFraction_pos hh.1 m) ht.1,
        mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh.1 m) ht.1.le⟩)
    have hb:recoveryBracket P.indices P.list.weight (T l) (F m)≤
        2*(ENNReal.ofReal (G₁*s^2)*(ENNReal.ofReal (M*h^(49/100:ℝ))+ENNReal.ofReal e)+
          ENNReal.ofReal (G₀*s^2*h^(49/100:ℝ))):=
      h₀.trans (mul_le_mul' le_rfl (add_le_add h₂ h₁))
    refine hb.trans_eq ?_
    have hG₁s:0≤G₁*s^2:=by positivity
    have hMhp:0≤M*h^(49/100:ℝ):=mul_nonneg hM (Real.rpow_nonneg hh.1.le _)
    have hG₀hp:0≤G₀*s^2*h^(49/100:ℝ):=mul_nonneg (mul_nonneg hG₀ (sq_nonneg s)) (Real.rpow_nonneg hh.1.le _)
    rw [←ENNReal.ofReal_add hMhp he.le,←ENNReal.ofReal_mul hG₁s,
      ←ENNReal.ofReal_add (mul_nonneg hG₁s (add_nonneg hMhp he.le)) hG₀hp,
      ←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num :0≤(2:ℝ)),
      ←ENNReal.ofReal_add (mul_nonneg (mul_nonneg hG (sq_nonneg s)) (Real.rpow_nonneg hh.1.le _)) (by positivity)]
    congr 1
    unfold G e
    field_simp [hG₁.ne'] <;> ring
  have hMeas(m i:ℕ)(hi:i∈P.indices):∃ Z:ℝ→ℝ≥0∞,Measurable Z∧∀t>0,Z t=F m i t:=
    S.phase_finite_cost_measurable hφ.continuous.measurable hφB h hh.1 m i hi
  classical
  let Z(m i:ℕ):ℝ→ℝ≥0∞:=if hi:i∈P.indices then Classical.choose (hMeas m i hi) else fun _=>0
  have hZ(m i:ℕ):Measurable (Z m i):=by
    by_cases hi:i∈P.indices
    · unfold Z;rw [dif_pos hi];exact (Classical.choose_spec (hMeas m i hi)).1
    · unfold Z;rw [dif_neg hi];exact measurable_const
  have hZE(m i:ℕ)(hi:i∈P.indices)(t:ℝ)(ht:0<t):Z m i t=F m i t:=by
    unfold Z;rw [dif_pos hi]
    exact (Classical.choose_spec (hMeas m i hi)).2 t ht
  have hZB(m:ℕ):recoveryBracket P.indices P.list.weight (T l) (Z m)≤
      ENNReal.ofReal (G*s^2*h^(49/100:ℝ))+ENNReal.ofReal (s^2*ε):=by
    refine (recoveryBracket_mono_ae P.indices P.list.weight (T l) (G:=F m) ?_).trans (hB m)
    intro i hi
    filter_upwards [Comparison.ae_time (T l)] with t ht
    rw [hZE m i hi t ht.1]
  have hLim(i:ℕ)(hi:i∈P.indices):∀ᵐt∂logTime (T l),Tendsto (fun m=>Z m i t) atTop (𝓝 (Hcost i t)):=by
    filter_upwards [Comparison.ae_time (T l)] with t ht
    simp_rw [hZE _ i hi t ht.1]
    have hF:=selected_phase_oscillating_source_memLp (P:=P) hφ.continuous.measurable hφB i t
    have hV:Measurable (V i t):=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
    have h:=phase_dyadic_gradient_limit hn hF (I l).pair (p l) hV (fun x _=>S.phaseEnlarged_bounds i hi t x) hh.1 ht.1
    change Tendsto (fun m=>F m i t) atTop (𝓝 (Hcost i t))
    unfold Hcost U
    rw [phaseUnscaledGraph_pos (P:=P) hφ.continuous.measurable hφB (mul_pos hh.1 ht.1).le]
    exact h
  exact phase_recoveryBracket_fatou P.indices P.list.weight (T l) hZ hLim hZB
end YauGap.Recovery
