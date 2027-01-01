module
public import Gap.Recovery.Section10.ActualPhaseP28Limit
public import Gap.Recovery.Section10.ActualPhaseP30DifferenceLimit
public import Gap.Recovery.Section10.ActualPhaseP30RowApprox
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_phase_P30_complete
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
      {N M U₀:ℝ}(hN:0≤N)(hM:0≤M)(hU₀:0≤U₀)
      (hφD:∀v,|deriv φ v|≤N)(hφDD:∀v,|deriv (deriv φ) v|≤M)
      (hψφD:∀v,|deriv (ψ*φ) v|≤U₀)
      (hSupp:∀v,4 < |v|→deriv (ψ*φ) v=0),
      ∀ {h:ℝ}(hh:h∈Ioc 0 1)(hSmall:2*A*h^(49/100:ℝ)≤1),
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowEnergyBracket (P:=Q.row k) hφ.continuous.measurable hφB
          ((S δ hδ k).second.displacementMarkerGradient (ψ*φ)) h else 0)≤
        ENNReal.ofReal (G*h^(49/200:ℝ)):=by
  obtain ⟨A₁,hA₁,G₁,hG₁,h28⟩:=actual_phase_P28_limit Q hZero hj hK hV hPg hPv hL hPa hAngle hC N₀ S
  obtain ⟨A₂,hA₂,hTel⟩:=actual_phase_P30_telescope_of_P28 Q hj hK hC S
  obtain ⟨A₃,hA₃,G₃,hG₃,Cχ,hCχ,Cθ,hCθ,C₀,hC₀,hDiff⟩:=actual_phase_P30_difference_limit Q hj hK hC S
  let A:=A₁+A₂+A₃
  let q:=(1/2:ℝ)^(49/200:ℝ)
  have hq:q<1:=Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  let G:=G₁/(1-q)+(G₃+3*Cχ)/2
  refine ⟨A,by unfold A;positivity,G,by unfold G;positivity,?_⟩
  intro φ ψ hφ hψ hφB hψB hψ1 N M U₀ hN hM hU₀ hφD hφDD hψφD hSupp h hh hSmall
  have hψφ:ContDiff ℝ ∞ (ψ*φ):=hψ.mul hφ
  have hψφB:∀v,|(ψ*φ) v|≤1:=fun v=>by rw [Pi.mul_apply,abs_mul];exact
    (mul_le_mul (hψB v) (hφB v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hp:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.1.le _
  have hSm₁:2*A₁*h^(49/100:ℝ)≤1:=(mul_le_mul_of_nonneg_right (by unfold A;linarith only [hA₂,hA₃]) hp).trans hSmall
  have hSm₂:2*A₂*h^(49/100:ℝ)≤1:=(mul_le_mul_of_nonneg_right (by unfold A;linarith only [hA₁,hA₃]) hp).trans hSmall
  have hSm₃:2*A₃*h^(49/100:ℝ)≤1:=(mul_le_mul_of_nonneg_right (by unfold A;linarith only [hA₁,hA₂]) hp).trans hSmall
  let ℓ(n:ℕ):ℝ:=(n:ℝ)+(2*K+1)
  have hℓ₁(n:ℕ):2*K≤ℓ n:=by unfold ℓ;linarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hℓ(n:ℕ):0<ℓ n:=by unfold ℓ;positivity
  let F δ k:=if hδ:0<δ then phaseRowEnergyBracket (P:=Q.row k) hφ.continuous.measurable hφB
    ((S δ hδ k).second.displacementMarkerGradient (ψ*φ)) h else 0
  let H n δ k:=if hδ:0<δ then phaseRowEnergyBracket (P:=Q.row k) hφ.continuous.measurable hφB
    ((S δ hδ k).localizedHD (ψ*φ) (ℓ n)) h else 0
  let err n δ k:=if hδ:0<δ then
      let R:=S δ hδ k;let l:=k+Q.offset;let P:=Q.row k
      let v i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        |⟪(I l).A x (R.second.displacementMarkerGradient (ψ*φ) i t x-R.localizedHD (ψ*φ) (ℓ n) i t x),v i t x⟫_ℝ|∂weighted (I l).ρ) else 0
  let η n:=ENNReal.ofReal (3/2*h^(49/200:ℝ))*(ENNReal.ofReal (Cθ/(ℓ n)^2)+
    ENNReal.ofReal (27*U₀^2)*(2*ENNReal.ofReal (3*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)))*ENNReal.ofReal (C₀/ℓ n))
  have hAnn(n m:ℕ):
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
        phaseRowAnnulusBracket (P:=Q.row k) hφ.continuous.measurable hφB ((S δ hδ k).localizedHD (ψ*φ) (ℓ n))
          (dyadicHeatFraction h m) (dyadicHeatFraction h (m+1)) else 0)≤
        ENNReal.ofReal (G₁*(dyadicHeatFraction h m)^(49/200:ℝ)):=by
    have hb:=phase_dyadic_fraction_pos_le hh.1 m
    have hb₁:dyadicHeatFraction h m∈Ioc 0 1:=⟨hb.1,hb.2.trans hh.2⟩
    have hbSmall:2*A₁*(dyadicHeatFraction h m)^(49/100:ℝ)≤1:=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.1.le hb.2 (by norm_num)) (by positivity)).trans hSm₁
    have he:dyadicHeatFraction h (m+1)=dyadicHeatFraction h m/2:=by unfold dyadicHeatFraction;rw [pow_succ];ring
    rw [he]
    exact h28 hφ hψ hφB hψB hψ1 hN hM hU₀ (hℓ₁ n) hφD hφDD hψφD hb₁ hbSmall
  have hH(n:ℕ):iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (H n)≤ENNReal.ofReal (G₁/(1-q)*h^(49/200:ℝ)):=
    hTel hφ hφB hN hM hφD hφDD hψφ hψφB hU₀ hψφD (hℓ n) hG₁ hh hSm₂ (hAnn n)
  have hErr(n:ℕ):iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (err n)≤
      ENNReal.ofReal ((G₃+3*Cχ)/2*h^(49/200:ℝ))+η n:=
    hDiff hφ hφB hN hM hφD hφDD hψφ hψφB hU₀ hψφD hSupp (ℓ n) (hℓ n) hh ⟨hh.1,le_rfl⟩ hSm₃
  have hPoint(n:ℕ):∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,F δ k≤H n δ k+err n δ k:=by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact Eventually.of_forall fun k=>by
      have hd:0<δ:=hδ
      simp only [F,H,err,dif_pos hd]
      exact (S δ hd k).phaseRowEnergy_approx hφ.continuous.measurable hφB hψφ (hℓ n) hh.1.le
  have hℓInf:Tendsto ℓ atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun n=>(ℓ n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hℓInf
  have h1:Tendsto (fun n=>C₀/ℓ n) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,mul_zero] using tendsto_const_nhds.mul hInv
  have h2:Tendsto (fun n=>Cθ/(ℓ n)^2) atTop (𝓝 0):=by simpa only [div_eq_mul_inv,inv_pow,zero_pow (by norm_num:2≠0),mul_zero] using tendsto_const_nhds.mul (hInv.pow 2)
  have h1':Tendsto (fun n=>ENNReal.ofReal (C₀/ℓ n)) atTop (𝓝 0):=by simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  have h2':Tendsto (fun n=>ENNReal.ofReal (Cθ/(ℓ n)^2)) atTop (𝓝 0):=by simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  have hη:Tendsto η atTop (𝓝 0):=by
    unfold η
    simpa only [mul_zero,add_zero] using ENNReal.Tendsto.const_mul
      (h2'.add (ENNReal.Tendsto.const_mul h1' (Or.inr (by finiteness)))) (Or.inr ENNReal.ofReal_ne_top)
  refine (iteratedUpper_le_of_approximation _ F H err η hPoint hH hErr hη).trans_eq ?_
  have hr:0≤h^(49/200:ℝ):=Real.rpow_nonneg hh.1.le _
  rw [←ENNReal.ofReal_add (mul_nonneg (div_nonneg hG₁ (sub_nonneg.mpr hq.le)) hr) (mul_nonneg (div_nonneg (add_nonneg hG₃ (mul_nonneg (by norm_num) hCχ)) (by norm_num)) hr)]
  congr 1
  unfold G
  ring
end YauGap.Recovery
