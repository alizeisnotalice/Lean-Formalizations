module
public import R532.Gliding.FirstStage

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap NNReal
noncomputable section

/-- Real small Schwartz stages for the actual first endpoint, with the true
simultaneous recurrence, stationary phase and physical half-cell lower bound. -/
theorem glideFirst_actual_input {α γ κ:ℝ}(hα:0<α)(hα₁:α<1)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x)
    (hSmall:actualLogWeight 0 γ κ =o[atTop] actualLogLevel 2):
    glideInputHypothesis (glideFirstInputs α γ κ) α (ENNReal.ofReal (1/2)):=by
  intro a B η eps ha ha' hB hη heps k
  let ε:=η/(8*(B+1))
  have hε:0<ε:=by unfold ε;positivity
  obtain ⟨c,hc,hc₁,hRec⟩:=glide_original_recurrence_selected hα hα₁ ha
  obtain ⟨A,hA,L,hL,hPhase⟩:=glideEndpoint_phase_sum (γ:=γ) (κ:=κ) hα hα₁ ha hB hc hc₁
  obtain ⟨C₁,hC₁,hNorm₁⟩:=glideFirstCandidate_weighted_uniform hα hα₁ ha hA hc hc₁ hB hWeight
  obtain ⟨C₂,hC₂,hNorm₂⟩:=glideFirstCandidate_L2_uniform hα hα₁ ha hA hc hc₁ hB hWeight
  let C:=max C₁ C₂
  have hC:0<C:=hC₁.trans_le (le_max_left _ _)
  have hAmp:=glideFirstAmplitude_tends hL hSmall
  have hBoth := (hRec ε hε).and (hPhase.and (hNorm₁.and (hNorm₂.and
    (((glidePhysicalStep_tends hα₁).eventually (eventually_lt_nhds (show (0:ℝ)<η/2 by positivity))).and
    (((glidePhysicalStep_tends hα₁).eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))).and
      (hAmp.eventually_ge_atTop (C/eps)))))))
  obtain ⟨N,hRecN,hPhaseN,hBound₁,hBound₂,hhη,hh₁,hBig⟩:=hBoth.exists
  obtain ⟨hN,hU,hV,hUV,hSum⟩:=hPhaseN
  let h:=glidePhysicalStep α N
  have hh:0<h:=Real.rpow_pos_of_pos hN _
  have hR:=glideBandHighScale_pos hA hN
  have hS:=glideBandLowScale_pos (c:=c) hα ha hN
  obtain ⟨T,hTc,hT,hSelect⟩:=hRecN
  obtain ⟨Z,hZ,E,hE,hBad,hPhases⟩:=hSelect (glideRealCenters B h)
  let f:=glideFirstCandidate α a A c γ κ B N Z hR hS
  let G:=glideGoodHalfCells B h E
  have hReal:glideReal f:=glideFirstCandidate_real _ _ _ _ _ _ _ _ Z hR hS
  have hG:MeasurableSet G:=glideGoodHalfCells_measurable B h E hE
  have hAmplitude:0<glideFirstAmplitude L γ κ N:=(div_pos hC heps).trans_le hBig
  have H₁:=hBound₁ Z hR hS
  have H₂:=hBound₂ Z hZ hR hS
  have hObserve:=glideFirst_good_observe hα hB hN hR hS hUV Z hZ T E hT hPhases hSum
  obtain ⟨g,hg,hg₂,hg₁,hgObs⟩:=glideFirst_scale_stage (α:=α) (γ:=γ) (κ:=κ) hAmplitude hC heps hBig hReal hG
    (H₂.trans (le_max_right _ _)) (H₁.trans (le_max_left _ _)) hObserve
  refine ⟨⟨g,T,G⟩,hg,hG,hg₂,(fun j _=>hg₁ j),hT,hgObs,?_⟩
  intro l r hl hr
  have H:=glideGoodHalfCells_volume hB hh hh₁.le hl hr hε.le E hBad
  have hLoss:h+4*(B+1)*ε≤η:=by
    have hE':4*(B+1)*ε=η/2:=by unfold ε;field_simp;ring
    rw [hE']
    linarith only [hhη.le]
  exact H.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hLoss))
/-- The first branch of the original Theorem 1.3. No stage, kernel,
recurrence or divergence premise is assumed. -/
theorem actual_first_endpoint_divergence {α γ κ:ℝ}(hα:0<α)(hα₁:α<1)
    (hWeight:∀ᶠ x:ℝ in atTop,1≤actualLogWeight 0 γ κ x)
    (hSmall:actualLogWeight 0 γ κ =o[atTop] actualLogLevel 2):
    ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g:Lp ℂ 1 (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/2) 0 γ κ)
          (f:TemperedDistribution ℝ ℂ)=(g:TemperedDistribution ℝ ℂ))∧
      ∀ᵐ x∂volume,GlideDiverges α f x:=by
  have H:=actual_gliding_paper_weights (fun _=>1) (fun _=>le_rfl) (α/2) 0 γ κ α (ENNReal.ofReal (1/2))
    (glideFirst_actual_input hα hα₁ hWeight hSmall) (by positivity) (by norm_num)
  obtain ⟨f,hf,hg,hDiv⟩:=H
  exact ⟨f,hf,hg 0,hDiv⟩

end
end R532
