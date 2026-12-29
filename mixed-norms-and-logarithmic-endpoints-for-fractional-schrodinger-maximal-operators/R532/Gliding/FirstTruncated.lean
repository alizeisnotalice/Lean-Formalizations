module
public import R532.Gliding.FirstEndpointFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap NNReal
noncomputable section

theorem glideFirstCandidate_support {α a A c γ κ B N:ℝ}(Z:ℤ→ℝ)
    (hR:0<glideBandHighScale A N)(hS:0<glideBandLowScale α a c N)
    (hUV:glideLowBand α a c N*N≤A*N):
    ∀ξ:ℝ,2*A*N≤|2*Real.pi*ξ|→(𝓕 (glideFirstCandidate α a A c γ κ B N Z hR hS)) ξ=0:=by
  intro ξ hξ
  have hSR:glideBandLowScale α a c N≤glideBandHighScale A N:=
    div_le_div_of_nonneg_right hUV (by positivity)
  have hRξ:2*glideBandHighScale A N≤|ξ|:=by
    unfold glideBandHighScale
    rw [abs_mul (2*Real.pi),abs_of_pos (by positivity)] at hξ
    have H:2*A*N/(2*Real.pi)≤|ξ|:=(div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (show 2*(A*N/(2*Real.pi))=2*A*N/(2*Real.pi) by ring).le.trans H
  unfold glideFirstCandidate
  rw [glideBandpassInput_fourier,glideBandpassSumSpectrum_apply,glideBandpass_zero_high hR hS hSR hRξ,mul_zero,mul_zero]

theorem glideLoglog_rescale {R:ℝ}(hR:0<R):
    ∀ᶠ M:ℝ in atTop,Real.log (Real.log M)/2≤Real.log (Real.log (M/R)):=by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (2*Real.log R)),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2*Real.log 2)] with M hM hLog hLog₂
  have hL:0<Real.log M:=zero_lt_two.trans_le ((le_max_left _ _).trans hLog)
  have hD:Real.log M/2≤Real.log (M/R):=by rw [Real.log_div hM.ne' hR.ne'];linarith [(le_max_right _ _).trans hLog]
  have H:=Real.log_le_log (show 0<Real.log M/2 by positivity) hD
  rw [Real.log_div hL.ne' (by norm_num : (2:ℝ)≠0)] at H
  change 2*Real.log 2≤Real.log (Real.log M) at hLog₂
  linarith only [H,hLog₂]

/-- Actual real, band-limited test sequences for the first endpoint. The
distribution lower bound holds in every subinterval up to any fixed loss,
and the support bound is the original angular frequency cutoff M. -/
theorem actual_first_endpoint_truncated_rate {α a B η:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hB:1≤B)(hη:0<η):
    ∃c>0,∃C>0,∀ᶠ M:ℝ in atTop,∃f:GlideSchwartz,∃T:Finset ℚ,∃E:Set ℝ,
      glideReal f ∧ MeasurableSet E ∧
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 0 0) f).toLp 1‖≤C ∧
      (∀ξ:ℝ,M≤|2*Real.pi*ξ|→(𝓕 f) ξ=0)∧
      (∀t∈T,(t:ℝ)∈Set.Ioo a (2*a)) ∧
      (∀x∈E,∃t∈T,c*Real.log (Real.log M)≤‖glideObserve α (t:ℝ) f x‖) ∧
      (∀l r:ℝ, -B ≤ l → r ≤ B →
        ENNReal.ofReal (1/2)*volume (Set.Icc l r)≤volume (E∩Set.Icc l r)+ENNReal.ofReal η):=by
  let ε:=η/(8*(B+1))
  have hε:0<ε:=by unfold ε;positivity
  have hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 0 0 x:=Eventually.of_forall (by intro x;simp [actualLogWeight])
  obtain ⟨c,hc,hc₁,hRec⟩:=glide_original_recurrence_selected hα hα₁ ha
  obtain ⟨A,hA,L,hL,hPhase⟩:=glideEndpoint_phase_sum (γ:=0) (κ:=0) hα hα₁ ha hB hc hc₁
  obtain ⟨C,hC,hNorm⟩:=glideFirstCandidate_weighted_uniform hα hα₁ ha hA hc hc₁ hB hWeight
  let R:=2*A
  have hR₀:0<R:=by unfold R;positivity
  have hNtop:Tendsto (fun M:ℝ=>M/R) atTop atTop:=by
    have H:= ((tendsto_id : Tendsto (fun x:ℝ=>x) atTop atTop)).const_mul_atTop (inv_pos.mpr hR₀)
    simpa only [div_eq_mul_inv,mul_comm,Function.comp_apply,id_eq] using H
  refine ⟨L/2,by positivity,C,hC,?_⟩
  filter_upwards [hNtop.eventually (hRec ε hε),hNtop.eventually hPhase,hNtop.eventually hNorm,
    hNtop.eventually ((glidePhysicalStep_tends hα₁).eventually (eventually_lt_nhds (show 0<η/2 by positivity))),
    hNtop.eventually ((glidePhysicalStep_tends hα₁).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))),
    glideLoglog_rescale hR₀] with M hRecN hPhaseN hBound hhη hh₁ hLog
  let N:=M/R
  obtain ⟨hN,hU,hV,hUV,hSum⟩:=hPhaseN
  let h:=glidePhysicalStep α N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  have hR:=glideBandHighScale_pos hA hN
  have hS:=glideBandLowScale_pos (c:=c) hα ha hN
  obtain ⟨T,hTc,hT,hSelect⟩:=hRecN
  obtain ⟨Z,hZ,E,hE,hBad,hPhases⟩:=hSelect (glideRealCenters B h)
  let f:=glideFirstCandidate α a A c 0 0 B N Z hR hS
  let G:=glideGoodHalfCells B h E
  have hReal:glideReal f:=glideFirstCandidate_real _ _ _ _ _ _ _ _ Z hR hS
  have hG:MeasurableSet G:=glideGoodHalfCells_measurable B h E hE
  have hSpec:∀ξ:ℝ,M≤|2*Real.pi*ξ|→(𝓕 f) ξ=0:=by
    have hEq:2*A*N=M:=by unfold N R;field_simp
    rw [← hEq]
    exact glideFirstCandidate_support Z hR hS hUV
  have hObs:=glideFirst_good_observe hα hB hN hR hS hUV Z hZ T E hT hPhases hSum
  refine ⟨f,T,G,hReal,hG,hBound Z hR hS,hSpec,hT,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,H⟩:=hObs x hx
    refine ⟨t,ht,?_⟩
    unfold glideFirstAmplitude actualLogWeight at H
    simp only [Real.rpow_zero,mul_one,div_one] at H
    exact (show L/2*Real.log (Real.log M)≤L*Real.log (Real.log N) by nlinarith only [mul_le_mul_of_nonneg_left hLog hL.le]).trans H
  · intro l r hl hr
    have H:=glideGoodHalfCells_volume hB hh hh₁.le hl hr hε.le E hBad
    have hLoss:h+4*(B+1)*ε≤η:=by
      have hE':4*(B+1)*ε=η/2:=by unfold ε;field_simp;ring
      rw [hE'];linarith only [hhη.le]
    exact H.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLoss))

end
end R532
