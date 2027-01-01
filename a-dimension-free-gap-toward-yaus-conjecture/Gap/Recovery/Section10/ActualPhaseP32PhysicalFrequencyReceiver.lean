module
public import Gap.Recovery.Section10.ActualPhaseP32FrequencyError
public import Gap.Recovery.Section10.ActualPhaseP32InitialHeatUniform
public import Gap.Recovery.Section10.ActualPhaseMovementFinal
public import Gap.Recovery.Section10.ActualPhaseP32OscSignedGradient
public import Gap.Recovery.Section10.ActualPhaseP32TailReceiver
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 3000000 in
theorem actual_phase_P32_physical_frequency_receiver
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hj:2≤j)(hK:0<K){C:ℝ}(hC:0≤C)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ)
    {ψ:ℝ→ℝ}(hψ:ContDiff ℝ ∞ ψ)(hψB:∀v,ψ v∈Icc 0 1)
    (hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1)
    {Dψ:ℝ}(hDψ:0≤Dψ)(hψD:∀v,|deriv ψ v|≤Dψ):
    ∃ M≥0,∀ freq:ℝ,∀ {h:ℝ}(hh:h∈Ioc 0 1),
      ∀ {G:ℝ}(hG:0≤G),
      let R δ k:=if hδ:0<δ then ENNReal.ofReal |phaseP32RoundAggregate (P:=Q.row k)
        (phaseCos_smooth freq).continuous.measurable (phaseCos_bound freq)
        ((S δ hδ k).second.displacementMarkerGradient (ψ*phaseCos freq)) h| else 0
      let J δ k:=if hδ:0<δ then ENNReal.ofReal |phaseP32RoundAggregate (P:=Q.row k)
        (phaseSin_smooth freq).continuous.measurable (phaseSin_bound freq)
        ((S δ hδ k).second.displacementMarkerGradient (ψ*phaseSin freq)) h| else 0
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) R≤ENNReal.ofReal (G*h^(49/200:ℝ))→
      iteratedUpper (𝓝[Ioi (0:ℝ)] 0) J≤ENNReal.ofReal (G*h^(49/200:ℝ))→
      (∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,∀hδ:0<δ,
        ∀i∈(Q.row k).indices,
        Integrable (fun t=>r.s (k+Q.offset)*(∫x,⟪(S δ hδ k).second.displacementMarkerGradient (ψ*phaseCos freq) i t x,
          roundH2Gradient (phaseScaledGraph (P:=Q.row k) (phaseCos_smooth freq).continuous.measurable
            (phaseCos_bound freq) h i t) x⟫_ℝ∂round (I (k+Q.offset)).dim)) (logTime (T (k+Q.offset)))∧
        Integrable (fun t=>r.s (k+Q.offset)*(∫x,⟪(S δ hδ k).second.displacementMarkerGradient (ψ*phaseSin freq) i t x,
          roundH2Gradient (phaseScaledGraph (P:=Q.row k) (phaseSin_smooth freq).continuous.measurable
            (phaseSin_bound freq) h i t) x⟫_ℝ∂round (I (k+Q.offset)).dim)) (logTime (T (k+Q.offset))))→
      limsup (fun k=>(Q.row k).list.physicalFrequencyBracket h freq) atTop≤ENNReal.ofReal ((2*G+M)*h^(49/200:ℝ)):=by
  obtain ⟨M,hM,hMove⟩:=actual_phase_movement_selected_tail Q hj hK hC hψ hψB hDψ hψD
  obtain ⟨A,hA,hLip⟩:=sec10_activation_cutoff_lip
  let M₀:=36*(8*Real.log 8+Real.log ((2^52:ℝ)*8)/48)
  have hM₀:0≤M₀:=by unfold M₀;positivity
  have hMass(k:ℕ):(Q.row k).list.mass≤ENNReal.ofReal M₀:=by
    have hm:=Q.boundedMass k
    rw [show (12:ℝ≥0∞)=ENNReal.ofReal 12 by norm_num,show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,
      ←ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),←ENNReal.ofReal_mul (by norm_num:0≤(12:ℝ))] at hm
    exact hm.trans_eq (by congr 1;unfold M₀;ring)
  refine ⟨M,hM,?_⟩
  intro freq h hh G hG R J hR hJ hI
  let outer:=𝓝[Ioi (0:ℝ)] 0
  let F(k:ℕ):=(Q.row k).list.physicalFrequencyBracket h freq
  let B:=M*h^(49/200:ℝ)
  let E(δ:ℝ):ℝ≥0∞:=2*ENNReal.ofReal (A*(Real.sqrt M₀*Real.sqrt (δ*C)))
  have hB:0≤B:=mul_nonneg hM (Real.rpow_nonneg hh.1.le _)
  have hE:Tendsto E outer (𝓝 0):=by
    have hCont:Continuous E:=by
      unfold E
      apply (ENNReal.continuous_const_mul (by norm_num : (2:ℝ≥0∞)≠⊤)).comp
      apply ENNReal.continuous_ofReal.comp
      fun_prop
    have he:E 0=0:=by unfold E; simp
    rw [←he]
    exact hCont.continuousAt.continuousWithinAt
  have hPoint:∀ᶠ δ in outer,∀ᶠ k in atTop,F k≤R δ k+J δ k+ENNReal.ofReal B+E δ:=by
    filter_upwards [self_mem_nhdsWithin,hI] with δ hδ hInt
    have hd:0<δ:=hδ
    filter_upwards [hInt] with k hk
    let s:=S δ hd k
    have hErr:=actual_phase_P32_frequency_error s hψ.continuous.measurable hψB freq hh.1
    have he:=actual_phase_P32_heat_aggregate s hψ hψB freq hh.1
      (fun i hi=>(hk hd i hi).1) (fun i hi=>(hk hd i hi).2)
    have hInit:=s.second.phaseInitialError_heat_bound_uniform hψ.continuous.measurable hψ1 hK hA hM₀ hC s.residual hLip (hMass k) hh.1
    have hMv:=hMove k δ hd s hh
    rw [he] at hErr
    unfold F R J E B
    simp only [dif_pos hd]
    exact hErr.trans (add_le_add (add_le_add
      ((ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))) hMv)
      (mul_le_mul' le_rfl hInit))
  have hlim : iteratedUpper outer (fun δ k=>F k)≤ENNReal.ofReal (G*h^(49/200:ℝ))+
      ENNReal.ofReal (G*h^(49/200:ℝ))+ENNReal.ofReal B+0:=by
    refine (iteratedUpper_mono hPoint).trans ((iteratedUpper_add_le _ _ _).trans ?_)
    apply add_le_add
    · refine (iteratedUpper_add_le _ _ _).trans (add_le_add
        ((iteratedUpper_add_le _ _ _).trans (add_le_add hR hJ)) ?_)
      simp only [iteratedUpper,limsup_const]
      exact le_rfl
    · simp only [iteratedUpper,limsup_const]
      exact hE.limsup_eq.le
  have hF:iteratedUpper outer (fun δ k=>F k)=limsup F atTop:=limsup_const _
  rw [hF,add_zero] at hlim
  refine hlim.trans_eq ?_
  have hz:0≤G*h^(49/200:ℝ):=mul_nonneg hG (Real.rpow_nonneg hh.1.le _)
  rw [←ENNReal.ofReal_add hz hz,←ENNReal.ofReal_add (add_nonneg hz hz) hB]
  congr 1
  unfold B
  ring
end YauGap.Recovery
