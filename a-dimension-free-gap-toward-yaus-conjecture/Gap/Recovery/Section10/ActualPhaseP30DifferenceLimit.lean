module
public import Gap.Recovery.Section10.ActualPhaseP30DifferenceBound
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

set_option maxHeartbeats 1800000 in
theorem actual_phase_P30_difference_limit
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ):
    ∃ A>0,∃ G≥0,∃ Cχ≥0,∃ Cθ≥0,∃ C₀≥0,
      ∀ {φ₀ φ₁:ℝ→ℝ}(hφ₀:ContDiff ℝ ∞ φ₀)(hφ₀B:∀v,|φ₀ v|≤1)
      {N N' M:ℝ}(hN:0≤N)(hN':0≤N')(hφD:∀v,|deriv φ₀ v|≤N)(hφDD:∀v,|deriv (deriv φ₀) v|≤N')
      (hφ₁:ContDiff ℝ ∞ φ₁)(hφ₁B:∀v,|φ₁ v|≤1)(hM:0≤M)(hφ₁D:∀v,|deriv φ₁ v|≤M)
      (hSupp:∀v,4 < |v|→deriv φ₁ v=0),∀ ℓ>0,
      ∀ {H h:ℝ}(hH:H∈Ioc 0 1)(hh:h∈Ioc 0 H)(hSmall:2*A*H^(49/100:ℝ)≤1),
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        let R:=S δ hδ k;let l:=k+Q.offset;let P:=Q.row k
        let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ₀.continuous.measurable hφ₀B h i t)
        recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
          |⟪(I l).A x (R.second.displacementMarkerGradient φ₁ i t x-R.localizedHD φ₁ ℓ i t x),F i t x⟫_ℝ|∂weighted (I l).ρ) else 0)≤
        ENNReal.ofReal ((G+3*Cχ)/2*h^(49/200:ℝ))+
        ENNReal.ofReal (3/2*h^(49/200:ℝ))*(ENNReal.ofReal (Cθ/ℓ^2)+
          ENNReal.ofReal (27*M^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*ENNReal.ofReal (C₀/ℓ)):=by
  obtain ⟨A,hA,G,hG,Cχ,hCχ,Cθ,hCθ,C₀,hC₀,hTail⟩:=actual_phase_P30_difference_bound Q hj hK hC
  refine ⟨A,hA,G,hG,Cχ,hCχ,Cθ,hCθ,C₀,hC₀,?_⟩
  intro φ₀ φ₁ hφ₀ hφ₀B N N' M hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D hSupp ℓ hℓ H h hH hh hSmall
  let q:=h^(49/200:ℝ)
  have hq:0<q:=Real.rpow_pos_of_pos hh.1 _
  have hq2:q*q=h^(49/100:ℝ):=by unfold q;rw [←Real.rpow_add hh.1];congr 1;norm_num
  let β:=q⁻¹
  have hβ:0<β:=inv_pos.mpr hq
  let a:=ENNReal.ofReal (27*M^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))
  let g η:=ENNReal.ofReal (β/2)*(ENNReal.ofReal (G*h^(49/100:ℝ))+ENNReal.ofReal η)+
    ENNReal.ofReal (1/(2*β))*3*(ENNReal.ofReal Cχ+ENNReal.ofReal (Cθ/ℓ^2)+a*ENNReal.ofReal (C₀/ℓ+η))
  have hg:Tendsto g (𝓝[Ioi (0:ℝ)] 0) (𝓝 (g 0)):=by
    have hη:Tendsto (fun η:ℝ=>ENNReal.ofReal η) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal 0)):=
      ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
    have hη':Tendsto (fun η:ℝ=>ENNReal.ofReal (C₀/ℓ+η)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal (C₀/ℓ+0))):=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds))
    unfold g
    exact (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hη) (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hη' (Or.inr (by unfold a;finiteness))))
        (Or.inr (by finiteness)))
  refine (phase_iteratedUpper_remove_error _ _ g _ ?_ hg).trans_eq ?_
  · intro η hη
    have hδSmall:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤H^(49/100:ℝ):=
      (eventually_le_nhds (Real.rpow_pos_of_pos hH.1 _)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hδSmall] with δ hδ hδH
    filter_upwards [hTail hφ₀ hφ₀B hN hN' hφD hφDD hφ₁ hφ₁B hM hφ₁D hSupp ℓ hℓ η hη] with k hk
    have hd:0<δ:=hδ
    rw [dif_pos hd]
    exact hk hH hh hd hδH hSmall (S δ hd k) β hβ
  · unfold g
    rw [ENNReal.ofReal_zero,add_zero,add_zero,←hq2,←ENNReal.ofReal_mul (by positivity:0≤β/2)]
    have he:β/2*(G*(q*q))=G/2*q:=by unfold β;field_simp [hq.ne']
    have he':1/(2*β)=q/2:=by unfold β;field_simp [hq.ne']
    rw [he,he',show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,←ENNReal.ofReal_mul (by positivity:0≤q/2),mul_add]
    rw [show q/2*3=3/2*q by ring]
    simp only [mul_add]
    rw [←ENNReal.ofReal_mul (by positivity:0≤3/2*q)]
    have heq:ENNReal.ofReal (G/2*q)+ENNReal.ofReal (3/2*q*Cχ)=
      ENNReal.ofReal ((G+3*Cχ)/2*q):=by
      rw [←ENNReal.ofReal_add (by positivity:0≤G/2*q) (by positivity:0≤3/2*q*Cχ)]
      congr 1;ring
    rw [←add_assoc,←add_assoc,heq,add_assoc]
    dsimp [q,a]
    simp only [mul_add]
end YauGap.Recovery
