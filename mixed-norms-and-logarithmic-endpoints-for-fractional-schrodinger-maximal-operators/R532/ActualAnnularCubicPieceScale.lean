module
public import R532.ActualAnnularCubicForward

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal FourierTransform ContDiff
noncomputable section
variable {E:Set ℝ}

def annularFreqCenter (j k:ℕ):ℝ:=(annularFreqLeft j k+annularFreqLeft j (k+1))/2

theorem annularFreqCenter_bounds (j k:ℕ)(hk:k<2^j):|annularFreqCenter j k|≤2:=by
  obtain ⟨h₁,h₂⟩:=AnnularPhase.annularFreqLeft_bounds j k hk
  have h:=annularFreqLeft_mono j (show k≤k+1 by omega)
  unfold annularFreqCenter
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem annularFreqCell_width (j k:ℕ):
    annularFreqLeft j (k+1)-annularFreqLeft j k=annularFreqWidth j:=by
  unfold annularFreqLeft
  push_cast;ring

def physicalScaledVector (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S):LineL2:=
  scaledFreqVector (physicalFrequencyCutoff f χ) (hχ.mul (Lp.stronglyMeasurable (𝓕 f:LineL2)).measurable)
    (physicalFrequencyCutoff_mem f χ hχ D hD hχD)
    (annularFreqLeft j k) (annularFreqLeft j (k+1)) (annularFreqCenter j k) S hS

theorem physicalScaledVector_support (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (j k:ℕ)(S:ℝ)(hS:0<S)(hW:S*annularFreqWidth j≤1):
    ∀ᵐξ∂volume,ξ∈Icc (-(1/2):ℝ) (1/2)∨physicalScaledVector f χ hχ D hD hχD j k S hS ξ=0:=by
  unfold physicalScaledVector
  apply scaledFreqVector_support _ _ _ _ _ _ _ hS rfl
  rwa[annularFreqCell_width]

theorem physicalScaled_amplitude (G:AnnularGraph E)(φ:ℝ→ℝ)(f:LineL2)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(j k:ℕ)(hk:k<2^j)(S:ℝ)(hS:8≤S)
    (hW:S*annularFreqWidth j≤1)(hc:G.phaseCompatible φ)(hR:1≤G.R/S^2)(u:ℝ):
    let ν:=annularFreqCenter j k
    let h:=physicalScaledVector f χ hχ D hD hχD j k S (by linarith)
    let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
    ‖actualPhaseEvolution (scaledPhaseReal φ ν S) h (fun _=>1) (G'.planeMap u)‖=
      physicalIntervalAmplitude φ (physicalFrequencyCutoff f χ) (G.planeMap (S^2*u))
        (annularFreqLeft j k) (annularFreqLeft j (k+1)):=by
  let ν:=annularFreqCenter j k
  let h:=physicalScaledVector f χ hχ D hD hχD j k S (by linarith)
  let G':=G.parabolicScale φ ν S hS (annularFreqCenter_bounds j k hk) hc hR
  let H:=actualScaledFrequency (physicalFrequencyCutoff f χ) (annularFreqLeft j k) (annularFreqLeft j (k+1)) ν S
  have he:h=ᵐ[volume] H:=scaledFreqVector_ae _ _ _ _ _ _ _ (by linarith)
  have hp:∀ξ∉Icc (-(1/2):ℝ) (1/2),H ξ=0:=by
    intro ξ hξ
    by_contra H'
    apply hξ
    apply actualScaledFrequency_support _ (show 0<S by linarith) rfl _ H'
    rwa[annularFreqCell_width]
  have hExt:actualPhaseEvolution (scaledPhaseReal φ ν S) H (fun _=>1) (G'.planeMap u)=
      actualPhaseEvolution (actualScaledPhase φ ν S) H (fun _=>1) (G'.planeMap u):=by
    unfold actualPhaseEvolution
    apply integral_congr_ae
    exact ae_of_all _ fun ξ=>by
      by_cases hξ:ξ∈Icc (-(1/2):ℝ) (1/2)
      · have hB:|ξ|≤3:=(abs_le.mpr hξ).trans (by norm_num)
        unfold physicalPhaseDensity
        dsimp only
        rw[scaledPhaseReal_value_eq φ hS (annularFreqCenter_bounds j k hk) hB]
        rfl
      · simp[physicalPhaseDensity,hp ξ hξ]
  change ‖actualPhaseEvolution (scaledPhaseReal φ ν S) h (fun _=>1) (G'.planeMap u)‖=_
  rw[actualPhaseEvolution_congr _ _ _ he,hExt]
  have hG:G'.planeMap u=projectionMap (deriv φ ν) S (G.planeMap (S^2*u)):=by
    unfold G' AnnularGraph.planeMap AnnularGraph.parabolicScale projectionMap
    dsimp;congr 1 <;> ring
  rw[hG]
  exact actualScaledFrequency_amplitude φ _ _ _ ν (by linarith) _

theorem physicalRetained_forward (G:AnnularGraph E)(φ:ℝ→ℝ)(h:LineL2)(X R u:ℝ):
    physicalForward φ G localFrequencyCutoff (actualSpatialRetain h X R) u=
      actualPhaseEvolution φ (actualLocalizedFrequency h X R) (fun _=>1) (G.planeMap u):=rfl

end
end R532
