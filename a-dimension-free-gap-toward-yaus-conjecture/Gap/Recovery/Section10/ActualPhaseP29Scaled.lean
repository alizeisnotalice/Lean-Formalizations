module
public import Gap.Recovery.Section10.ActualPhaseP29GradientTail
public import Gap.Endpoint.CommonRetainedPhaseVolume

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

def phaseScaledGraph {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ)(i:ℕ)(t:ℝ):RoundDomain (I k).dim:=
  (r.s k)⁻¹ • phaseUnscaledGraph (P:=P) hφ hφB h i t

theorem phaseScaledGraph_eq {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1){h t:ℝ}(ht:0≤h*t)(i:ℕ):
    let n:=(I k).dim;let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
    let F:=(selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).toLp _
    roundH2Value (phaseScaledGraph (P:=P) hφ hφB h i t)=(r.s k)⁻¹ • roundHeatL2Primitive hn ht F ∧
      roundH2D n (phaseScaledGraph (P:=P) hφ hφB h i t)=(r.s k)⁻¹ • (F-roundHeatL2At hn (h*t) F):=by
  intro n hn F
  unfold phaseScaledGraph
  rw [phaseUnscaledGraph_pos hφ hφB ht i,map_smul,map_smul]
  exact ⟨congrArg ((r.s k)⁻¹ • ·) (roundPrimitiveGraphMap_spec hn ht F).1,
    congrArg ((r.s k)⁻¹ • ·) (roundPrimitiveGraphMap_spec hn ht F).2⟩

set_option maxHeartbeats 1800000 in
theorem phaseScaledGraph_volume {J k:ℕ}{T α:ℝ}
    (P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
    (hj:j∈Finset.Icc 2 J)(hK:0<K)(IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1){h:ℝ}(hh:h∈Ioc 0 1):
    recoveryBracket P.indices P.list.weight T (fun i t=>ENNReal.ofReal ((r.s k)*‖roundH2Gradient
      (phaseScaledGraph (P:=P) hφ hφB h i t)‖^2))≤
      ENNReal.ofReal (4*traceConstant 16*h^(49/100:ℝ)*(c j*(1/4:ℝ)^4)⁻¹)*P.list.mass:=by
  let n:=(I k).dim
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  obtain ⟨U,hU,hB⟩:=P.O.retained_phase_volume hj P.indices P.hN
    (weightedH2Value (p k) (recoverySelectedMajorant I r p k)) hK hh P.hPos c hc
    P.hq P.Q P.hQ IN (fun i x=>φ (P.list.f i x))
    (fun i _=>hφ.comp (P.list.f_smooth i).continuous.measurable) (fun i x=>hφB _)
  rw [P.list_mass]
  refine (recoveryBracket_mono_ae P.indices P.list.weight T
    (G:=fun i t=>ENNReal.ofReal ((r.s k)*‖roundH2Gradient (U i t)‖^2)) ?_).trans hB
  intro i hi
  filter_upwards [Comparison.ae_time T] with t ht
  obtain ⟨h₂,he,_⟩:=hU i hi t ht
  have hEq:phaseScaledGraph (P:=P) hφ hφB h i t=U i t:=by
    apply roundH2Value_injective hn
    have hV:=(phaseScaledGraph_eq (P:=P) hφ hφB (mul_pos hh.1 ht.1).le i).1
    rw [he,hV]
    have hE:(selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).toLp _=h₂.toLp _:=by
      apply Lp.ext
      filter_upwards [(selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t).coeFn_toLp,h₂.coeFn_toLp] with x hx hy
      rw [hx,hy]
      rfl
    rw [hE]
  rw [hEq]

set_option maxHeartbeats 1800000 in
theorem phaseScaledGraph_weighted_cost {J k:ℕ}{T α:ℝ}
    {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    (S:ActualPhaseP18Data P δ C hδ)
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1)(h:ℝ):
    let τ:=weighted (I k).ρ
    let U i t:=roundH2Gradient (phaseUnscaledGraph (P:=P) hφ hφB h i t)
    let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ hφB h i t)
    recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (S.second.enlargedValue i t x*⟪(I k).A x (F i t x),F i t x⟫_ℝ)∂τ)=
      ENNReal.ofReal ((r.s k)⁻¹^2)*recoveryBracket P.indices P.list.weight T
      (fun i t=>∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)∂τ):=by
  intro τ U F
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  let a:=ENNReal.ofReal (s⁻¹^2)
  let G i t:=∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)∂τ
  have he (i:ℕ)(t:ℝ): (∫⁻x,ENNReal.ofReal (S.second.enlargedValue i t x*
      ⟪(I k).A x (F i t x),F i t x⟫_ℝ)∂τ)=a*G i t:=by
    unfold G
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr_ae
    have hCoe:(F i t)=s⁻¹ • U i t:=by unfold F phaseScaledGraph;rw [map_smul]
    have he':F i t=ᵐ[round (I k).dim] fun x=>s⁻¹ • U i t x:=by
      rw [hCoe]
      exact Lp.coeFn_smul _ _
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le he'] with x hx
    rw [hx,map_smul,real_inner_smul_left,real_inner_smul_right]
    change _=ENNReal.ofReal (s⁻¹^2)*ENNReal.ofReal (S.second.enlargedValue i t x*⟪(I k).A x (U i t x),U i t x⟫_ℝ)
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  have hRepr:recoveryBracket P.indices P.list.weight T (fun i t=>∫⁻x,ENNReal.ofReal
      (S.second.enlargedValue i t x*⟪(I k).A x (F i t x),F i t x⟫_ℝ)∂τ)=
        recoveryBracket P.indices P.list.weight T (fun i t=>a*G i t):=by
    unfold recoveryBracket
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    exact lintegral_congr (he i)
  rw [hRepr]
  change recoveryBracket P.indices P.list.weight T (fun i t=>a*G i t)=a*recoveryBracket P.indices P.list.weight T G
  unfold recoveryBracket
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl
end YauGap.Recovery
