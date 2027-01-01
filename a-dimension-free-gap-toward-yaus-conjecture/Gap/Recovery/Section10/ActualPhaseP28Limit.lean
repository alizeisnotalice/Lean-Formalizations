module
public import Gap.Recovery.Section10.ActualPhaseP30Telescope
public import Gap.Recovery.ActualPhaseP28Tail
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 1900000 in
theorem actual_phase_P28_limit
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k j l,(Q.row k).O.N j≤l→(Q.row k).O.up j l=0∧(Q.row k).O.un j l=0)
    (hj:2≤j)(hK:0<K)(hV:0≤V)(hPg:0≤Pg)(hPv:0≤Pv)(hL:LipschitzWith L dyadicAmplitudeCutoff)
    {Pang:ℝ}(hPa:0≤Pang)
    (hAngle:∀k,∀ε∈Ioc (0:ℝ) (1/2),∀W:ℕ→Amb (I (k+Q.offset)).dim→ℝ,
      (∀i,Charge (W i))→(∀i,W i=ᵐ[weighted (I (k+Q.offset)).ρ] ((Q.row k).Q i).weight)→
      (∀i,raw ((I (k+Q.offset)).ρ*W i)=((Q.row k).Q i).law)→
        phaseP25MixedAngleCost (Q.row k) W ε≤ENNReal.ofReal (Pang*r.s (k+Q.offset)))
    {C:ℝ}(hC:0≤C)(N₀:∀k,PhaseNormalSampling (I (k+Q.offset)).A)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ):
    ∃ A>0,∃ G≥0,
      ∀ {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hψ:ContDiff ℝ ∞ ψ)(hφB:∀v,|φ v|≤1)(hψB:∀v,|ψ v|≤1)
      (hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
      {N M U₀ ℓ:ℝ}(hN:0≤N)(hM:0≤M)(hU₀:0≤U₀)(hℓ:2*K≤ℓ)
      (hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
      (hψφD:∀v,|deriv (ψ*φ) v|≤U₀),
      ∀ {b:ℝ}(hb:b∈Ioc 0 1)(hSmall:2*A*b^(49/100:ℝ)≤1),
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowAnnulusBracket (P:=Q.row k) hφ.continuous.measurable hφB ((S δ hδ k).localizedHD (ψ*φ) ℓ) b (b/2) else 0)≤
        ENNReal.ofReal (G*b^(49/200:ℝ)):=by
  obtain ⟨R,hR,A,hA,G,hG,hTail⟩:=actual_phase_P28_selected_tail Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀
  refine ⟨A,hA,G,hG,?_⟩
  intro φ ψ hφ hψ hφB hψB hψ1 N M U₀ ℓ hN hM hU₀ hℓ hφD hφDD hψφD b hb hSmall
  obtain ⟨B₁,hB₁,h⟩:=hTail hφ hψ hφB hψB hψ1 hN hM hU₀ hℓ hφD hφDD hψφD
  let g η:=ENNReal.ofReal (G*b^(49/200:ℝ))+ENNReal.ofReal η+ENNReal.ofReal (B₁*min 1 η)
  have hg:Tendsto g (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal (G*b^(49/200:ℝ)))):=by
    have hη:Tendsto (fun η:ℝ=>ENNReal.ofReal η) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal 0)):=
      ENNReal.continuous_ofReal.continuousAt.continuousWithinAt
    have ht:Tendsto (fun η:ℝ=>B₁*min 1 η) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (B₁*min 1 0)):=
      tendsto_const_nhds.mul (tendsto_const_nhds.min (tendsto_id.mono_left nhdsWithin_le_nhds))
    have ht':Tendsto (fun η:ℝ=>ENNReal.ofReal (B₁*min 1 η)) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (ENNReal.ofReal (B₁*min 1 0))):=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simpa only [g,min_eq_right (show (0:ℝ)≤1 by norm_num),mul_zero,ENNReal.ofReal_zero,add_zero] using (tendsto_const_nhds.add hη).add ht'
  apply phase_iteratedUpper_remove_error _ _ g _ ?_ hg
  intro η hη
  let ζ:=min (1:ℝ) η
  have hζ:ζ∈Ioc (0:ℝ) 1:=⟨lt_min (by norm_num) hη,min_le_left _ _⟩
  have hr:0<R:=zero_lt_one.trans_le hR
  have hd1:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤ζ^4:=(eventually_le_nhds (pow_pos hζ.1 4)).filter_mono nhdsWithin_le_nhds
  have hd2:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤b^(49/100:ℝ):=(eventually_le_nhds (Real.rpow_pos_of_pos hb.1 _)).filter_mono nhdsWithin_le_nhds
  have hd3:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,δ≤1/R:=(eventually_le_nhds (one_div_pos.mpr hr)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hd1,hd2,hd3] with δ hδ hδ1 hδ2 hδ3
  have hd:0<δ:=hδ
  filter_upwards [h η hη] with k hk
  rw [dif_pos hd]
  have hδR:R*δ≤1:=by rw [mul_comm];exact (le_div_iff₀ hr).mp hδ3
  have hBound:=hk hb hd hζ hδ1 hδ2 hδR hSmall (S δ hd k)
  refine le_trans ?_ hBound
  unfold phaseRowAnnulusBracket
  apply recoveryBracket_mono_ae
  intro i hi
  filter_upwards [] with t
  apply ENNReal.ofReal_le_ofReal
  linarith only [abs_nonneg (∫x,⟪(I (k+Q.offset)).A x ((S δ hd k).localizedHD (ψ*φ) ℓ i t x),
    roundH2Gradient (phaseScaledGraph (P:=Q.row k) hφ.continuous.measurable hφB b i t-
      phaseScaledGraph (P:=Q.row k) hφ.continuous.measurable hφB (b/2) i t) x⟫_ℝ∂weighted (I (k+Q.offset)).ρ)]
end YauGap.Recovery
