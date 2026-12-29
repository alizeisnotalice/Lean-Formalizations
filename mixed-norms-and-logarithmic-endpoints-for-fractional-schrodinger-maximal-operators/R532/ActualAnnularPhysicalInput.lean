module
public import R532.ActualAnnularFrequencySum
public import R532.ActualAnnularParabolicIntegral
public import R532.ActualAnnularDualFar

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal FourierTransform
noncomputable section

def annularPhysicalInput (f:LineL2):AnnularL2 baseν:=
  ((Lp.memLp (𝓕 f:LineL2)).mono_measure (Measure.restrict_le_self (s:=Ioc (-2:ℝ) 2))).toLp _

theorem annularPhysicalInput_ae (f:LineL2):(annularPhysicalInput f:ℝ→ℂ)=ᵐ[baseν](𝓕 f:LineL2):=
  MemLp.coeFn_toLp _

theorem annularPhysicalInput_norm (f:LineL2):‖annularPhysicalInput f‖≤‖f‖:=by
  rw[←Lp.norm_fourier_eq f]
  have he:‖annularPhysicalInput f‖^2=∫ξ,‖annularPhysicalInput f ξ‖^2∂baseν:=by
    simpa using annularLp_norm_square baseν (annularPhysicalInput f) (Lp.memLp _)
  rw[←Real.sqrt_sq (norm_nonneg (annularPhysicalInput f)),←Real.sqrt_sq (norm_nonneg (𝓕 f:LineL2)),
    he,frequencyL2_norm_sq]
  apply Real.sqrt_le_sqrt
  rw[integral_congr_ae (show (fun ξ=>‖annularPhysicalInput f ξ‖^2)=ᵐ[baseν]fun ξ=>‖(𝓕 f:LineL2) ξ‖^2 by
    filter_upwards[annularPhysicalInput_ae f] with ξ h;rw[h])]
  exact integral_mono_measure (Measure.restrict_le_self (s:=Ioc (-2:ℝ) 2)) (ae_of_all _ fun ξ=>sq_nonneg _) ((Lp.memLp (𝓕 f:LineL2)).integrable_norm_pow (by norm_num))

def physicalFrequencyCutoff (f:LineL2)(χ:ℝ→ℂ):ℝ→ℂ:=fun ξ=>χ ξ*(𝓕 f:LineL2) ξ

theorem physicalFrequencyCutoff_mem (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)
    (hχD:∀ξ,‖χ ξ‖≤D):MemLp (physicalFrequencyCutoff f χ) 2:=by
  apply ((Lp.memLp (𝓕 f:LineL2)).norm.const_mul D).mono'
  · exact (hχ.mul (Lp.stronglyMeasurable _).measurable).aestronglyMeasurable
  · exact ae_of_all _ fun ξ=>by
      unfold physicalFrequencyCutoff
      rw[norm_mul]
      exact mul_le_mul_of_nonneg_right (hχD ξ) (norm_nonneg _)

theorem physicalFrequencyCutoff_rep (f:LineL2)(χ:ℝ→ℂ)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    annularFrequencyRep (annularPhysicalInput f) χ=ᵐ[volume]physicalFrequencyCutoff f χ:=by
  have hA:annularFrequencyRep (annularPhysicalInput f) χ=ᵐ[baseν]physicalFrequencyCutoff f χ:=by
    filter_upwards[annularFrequencyRep_ae (annularPhysicalInput f) χ,annularPhysicalInput_ae f] with ξ h₁ h₂
    rw[h₁,h₂];rfl
  filter_upwards [ae_imp_of_ae_restrict hA] with ξ hξ
  by_cases H:ξ∈Ioc (-2:ℝ) 2
  · exact hξ H
  · have hc':χ ξ=0:=hc ξ fun h=>H ⟨by linarith[h.1],by linarith[h.2]⟩
    simp[annularFrequencyRep,H,physicalFrequencyCutoff,hc']

theorem physicalFrequencyCutoff_integrable (f:LineL2)(χ:ℝ→ℂ)(hχ:Measurable χ)(D:ℝ)(hD:0≤D)
    (hχD:∀ξ,‖χ ξ‖≤D)(hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):Integrable (physicalFrequencyCutoff f χ):=by
  apply (integrableOn_iff_integrable_of_support_subset (s:=Icc (-9/8:ℝ) (9/8)) ?_).mp
    (((physicalFrequencyCutoff_mem f χ hχ D hD hχD).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  intro ξ h
  by_contra H
  exact h (by simp[physicalFrequencyCutoff,hc ξ H])

end
end R532
