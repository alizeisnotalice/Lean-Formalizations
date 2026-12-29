module
public import R532.ActualAnnularCubicProjectionMass

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform ComplexConjugate ContDiff
noncomputable section
variable {E:Set ℝ}

def physicalForward (φ:ℝ→ℝ)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)(u:ℝ):ℂ:=
    actualPhaseEvolution φ (physicalFrequencyCutoff f χ) (fun _=>1) (G.planeMap u)

theorem physicalForward_full (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(u:ℝ):
    physicalForward P.phi G χ f u=P.fullForward G χ (annularPhysicalInput f) u/(2*(Real.pi:ℂ)):=by
  unfold physicalForward fullForward
  rw[←actualPhaseEvolution_congr P.phi _ _ (physicalFrequencyCutoff_rep f χ hc)]
  exact P.frequencyRep_full G χ (annularPhysicalInput f) u

theorem physicalForward_dyadic (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(j k:ℕ)(u:ℝ):
    physicalIntervalAmplitude P.phi (physicalFrequencyCutoff f χ) (G.planeMap u)
      (annularFreqLeft j k) (annularFreqLeft j (k+1))=
      ‖P.dyadicForward G χ (annularPhysicalInput f) j k u‖/(2*Real.pi):=by
  unfold physicalIntervalAmplitude
  have he:(∫ξ in Ico (annularFreqLeft j k) (annularFreqLeft j (k+1)),
        physicalPhaseDensity P.phi (physicalFrequencyCutoff f χ) (G.planeMap u) ξ)=
      annularFreqIntegral (physicalPhaseDensity P.phi (annularFrequencyRep (annularPhysicalInput f) χ)
        (G.planeMap u)) j k:=by
    unfold annularFreqIntegral annularFreqCell
    apply integral_congr_ae
    filter_upwards [(physicalFrequencyCutoff_rep f χ hc).symm.filter_mono (ae_mono Measure.restrict_le_self)] with ξ hξ
    simp only[physicalPhaseDensity,hξ]
  rw[he,P.frequencyRep_dyadic,norm_div,norm_mul]
  simp[dyadicForward,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]

theorem physicalForward_measurable (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(hχ:Measurable χ)(hφ:Measurable P.phi):
    Measurable (physicalForward P.phi G χ f):=by
  have H:∀u,physicalForward P.phi G χ f u=P.fullForward G χ (annularPhysicalInput f) u/(2*(Real.pi:ℂ)):=
    physicalForward_full P G χ f hc
  rw[show physicalForward P.phi G χ f=(fun u=>P.fullForward G χ (annularPhysicalInput f) u/(2*(Real.pi:ℂ))) from funext H]
  exact (P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const (annularPhysicalInput f)).div_const _

theorem physicalForward_sup (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)(u:ℝ):
    ‖physicalForward P.phi G χ f u‖≤D*‖f‖:=by
  rw[physicalForward_full P G χ f hc,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  apply (div_le_iff₀ Real.two_pi_pos).mpr
  have H:=P.fullForward_sup G χ hχ hφ D hD hχD (annularPhysicalInput f) u
  have H':=annularPhysicalInput_norm f
  have Hp:1≤Real.pi:=by linarith[Real.two_le_pi]
  exact H.trans ((mul_le_mul_of_nonneg_left H' (show 0≤2*D by positivity)).trans
    (by nlinarith[mul_le_mul_of_nonneg_right Hp (show 0≤2*D*‖f‖ by positivity)]))

theorem physicalForward_restrict (φ:ℝ→ℝ)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    {F:Set ℝ}(h:F⊆E)(u:ℝ):physicalForward φ (G.restrictGraph h) χ f u=physicalForward φ G χ f u:=rfl

end
end R532
