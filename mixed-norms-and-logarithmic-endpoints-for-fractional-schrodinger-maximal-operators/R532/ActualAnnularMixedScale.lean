module
public import R532.ActualAnnularMixedAt

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 2000000

theorem actualScaledFrequency_support_general (h:ℝ→ℂ)(a b ν S:ℝ)(hS:0<S):
    Function.support (actualScaledFrequency h a b ν S)⊆Icc (S*(a-ν)) (S*(b-ν)):=by
  intro ξ hξ
  have h:(ν+ξ/S)∈Ico a b:=by
    by_contra! he
    exact hξ (by simp[actualScaledFrequency,he])
  exact ⟨by nlinarith[(le_div_iff₀ hS).mp (show a-ν≤ξ/S by linarith[h.1])],
    by nlinarith[(div_le_iff₀ hS).mp (show ξ/S≤b-ν by linarith[h.2])]⟩

theorem scaledFreqVector_inverse_general (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S):
    ∀ᵐy∂volume,(𝓕⁻ (scaledFreqVector h hh hLp a b ν S hS):LineL2) y=
      linePhase (-ν) (S*y)*𝓕⁻ ((Ico a b).indicator h) (S*y):=by
  have hI:Integrable (actualScaledFrequency h a b ν S):=
    (integrableOn_iff_integrable_of_support_subset (actualScaledFrequency_support_general h a b ν S hS)).mp
      (((actualScaledFrequency_memLp h hh hLp a b ν hS).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  filter_upwards[lineInv_toLp (actualScaledFrequency_memLp h hh hLp a b ν hS) hI] with y hy
  change (𝓕⁻ (scaledFreqVector h hh hLp a b ν S hS):LineL2) y=_ at hy
  rw[hy,actualScaledFrequency_inv _ _ _ _ hS]

def mixedScaledFrequency (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (a b ν S:ℝ)(hS:0<S):LineL2:=
  scaledFreqVector (physicalFrequencyCutoff f χ) (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)
    (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b ν S hS

def mixedScaledInput (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (a b ν S:ℝ)(hS:0<S):LineL2:=
  𝓕⁻ (mixedScaledFrequency f χ hχ D hD hχD a b ν S hS)

theorem mixedScaledInput_power (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (a b ν S:ℝ)(hS:0<S)(p:ℝ):
    physicalPMass p (mixedScaledInput f χ hχ D hD hχD a b ν S hS)=
      S⁻¹*(∫y,‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) y‖^p):=by
  unfold physicalPMass mixedScaledInput mixedScaledFrequency
  have h:=scaledFreqVector_inverse_general (physicalFrequencyCutoff f χ)
    (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable) (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b ν S hS
  have he:(fun y=>‖(𝓕⁻ (scaledFreqVector (physicalFrequencyCutoff f χ)
      (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable) (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b ν S hS):LineL2) y‖^p)=ᵐ[volume]
        fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) (S*y)‖^p:=by
    filter_upwards[h] with y hy
    rw[hy,norm_mul,linePhase_norm,one_mul]
  rw[integral_congr_ae he]
  have H:=Measure.integral_comp_mul_left (fun x=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) x‖^p) S
  simpa [abs_of_pos (inv_pos.mpr hS),smul_eq_mul] using H

theorem mixedScaledInput_memLp (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (a b ν S:ℝ)(hS:0<S)(p:ℝ)(hp:0<p)
    (hI:Integrable (fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) y‖^p)):
    MemLp (mixedScaledInput f χ hχ D hD hχD a b ν S hS:ℝ→ℂ) (ENNReal.ofReal p):=by
  let g:=mixedScaledInput f χ hχ D hD hχD a b ν S hS
  have hI':Integrable (fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) (S*y)‖^p):=
    (integrable_comp_mul_left_iff _ hS.ne').mpr hI
  have he:(fun y=>‖g y‖^p)=ᵐ[volume]fun y=>‖𝓕⁻ ((Ico a b).indicator (physicalFrequencyCutoff f χ)) (S*y)‖^p:=by
    filter_upwards[scaledFreqVector_inverse_general (physicalFrequencyCutoff f χ)
      (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable) (physicalFrequencyCutoff_mem f χ hχ D hD hχD) a b ν S hS] with y hy
    change g y=_ at hy
    rw[hy,norm_mul,linePhase_norm,one_mul]
  exact (integrable_norm_rpow_iff (Lp.aestronglyMeasurable g) (by simpa [ENNReal.ofReal_eq_zero] using hp) (by simp)).mp (by
    simpa [ENNReal.toReal_ofReal hp.le] using hI'.congr he.symm)

theorem mixedScaledInput_amplitude {E:Set ℝ}(G:AnnularGraph E)(φ:ℝ→ℝ)(f:LineL2)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(a b ν S:ℝ)(hS:8≤S)(hν:|ν|≤2)
    (ha:S*(a-ν)≥ -3)(hb:S*(b-ν)≤3)
    (hc:G.phaseCompatible φ)(hR:1≤G.R/S^2)(ψ:ℝ→ℂ)
    (hψ:∀ξ∈Icc (S*(a-ν)) (S*(b-ν)),ψ ξ=1)(u:ℝ):
    let g:=mixedScaledInput f χ hχ D hD hχD a b ν S (by linarith)
    let G':=G.parabolicScale φ ν S hS hν hc hR
    ‖physicalForward (scaledPhaseReal φ ν S) G' ψ g u‖=
      physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap (S^2*u)) a b:=by
  let h:=mixedScaledFrequency f χ hχ D hD hχD a b ν S (by linarith)
  let g:=mixedScaledInput f χ hχ D hD hχD a b ν S (by linarith)
  let G':=G.parabolicScale φ ν S hS hν hc hR
  let F:=actualScaledFrequency (physicalFrequencyCutoff f χ) a b ν S
  have he:h=ᵐ[volume]F:=scaledFreqVector_ae _ _ _ _ _ _ _ (by linarith)
  have hSup:Function.support F⊆Icc (S*(a-ν)) (S*(b-ν)):=actualScaledFrequency_support_general _ _ _ _ _ (by linarith)
  have hPhysical:physicalFrequencyCutoff g ψ=ᵐ[volume]F:=by
    have hFour:(𝓕 g:LineL2)=h:=fourier_fourierInv_eq h
    filter_upwards[he] with ξ hx
    unfold physicalFrequencyCutoff
    rw[hFour,hx]
    by_cases hh:F ξ=0
    · rw[hh,mul_zero]
    · rw[hψ ξ (hSup hh),one_mul]
  change ‖actualPhaseEvolution (scaledPhaseReal φ ν S) (physicalFrequencyCutoff g ψ) (fun _=>1) (G'.planeMap u)‖=_
  rw[actualPhaseEvolution_congr _ _ _ hPhysical]
  have hExt:actualPhaseEvolution (scaledPhaseReal φ ν S) F (fun _=>1) (G'.planeMap u)=
      actualPhaseEvolution (actualScaledPhase φ ν S) F (fun _=>1) (G'.planeMap u):=by
    unfold actualPhaseEvolution
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      by_cases hξ:F ξ=0
      · simp[physicalPhaseDensity,hξ]
      · have hP:=hSup hξ
        have hB:|ξ|≤3:=abs_le.mpr ⟨ha.trans hP.1,hP.2.trans hb⟩
        unfold physicalPhaseDensity
        dsimp only
        rw[scaledPhaseReal_value_eq φ hS hν hB]
        rfl
  rw[hExt]
  have hG:G'.planeMap u=projectionMap (deriv φ ν) S (G.planeMap (S^2*u)):=by
    unfold G' AnnularGraph.planeMap AnnularGraph.parabolicScale projectionMap
    dsimp;congr 1 <;> ring
  rw[hG]
  exact actualScaledFrequency_amplitude φ _ _ _ ν (by linarith) _

end
end R532
