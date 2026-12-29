module
public import R532.ActualCFJLZLocalCutoff

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology ComplexConjugate InnerProductSpace
set_option maxHeartbeats 1000000

abbrev FrequencyL2:=Lp ℂ 2 (volume:Measure ℝ)

/-- Actual physical spatial window in the standard 2π Fourier convention.
For physical x, the inverse-transform variable is x/(2π). -/
def actualSpatialWindow (X₀ R:ℝ):Set ℝ:=Icc ((X₀-R)/(2*Real.pi)) ((X₀+R)/(2*Real.pi))

theorem actualSpatialWindow_measurable (X₀ R:ℝ):MeasurableSet (actualSpatialWindow X₀ R):=measurableSet_Icc

def actualSpatialRetain (h:FrequencyL2)(X₀ R:ℝ):FrequencyL2:=
  ((Lp.memLp (𝓕⁻ h:FrequencyL2)).indicator (actualSpatialWindow_measurable X₀ R).nullMeasurableSet).toLp
    ((actualSpatialWindow X₀ R).indicator (𝓕⁻ h:FrequencyL2))

theorem actualSpatialRetain_ae (h:FrequencyL2)(X₀ R:ℝ):
    (actualSpatialRetain h X₀ R:ℝ → ℂ)=ᵐ[volume](actualSpatialWindow X₀ R).indicator (𝓕⁻ h:FrequencyL2):=
  MemLp.coeFn_toLp _

abbrev localRawFrequency (h:FrequencyL2)(X₀ R:ℝ):FrequencyL2:=𝓕 (actualSpatialRetain h X₀ R)

def actualLocalizedFrequency (h:FrequencyL2)(X₀ R:ℝ)(ξ:ℝ):ℂ:=
  localFrequencyCutoff ξ*localRawFrequency h X₀ R ξ

theorem actualLocalizedFrequency_measurable (h:FrequencyL2)(X₀ R:ℝ):
    Measurable (actualLocalizedFrequency h X₀ R):=
  localFrequencyCutoff_smooth.continuous.measurable.mul (Lp.stronglyMeasurable (localRawFrequency h X₀ R)).measurable

theorem actualLocalizedFrequency_memLp (h:FrequencyL2)(X₀ R:ℝ):
    MemLp (actualLocalizedFrequency h X₀ R) 2 volume:=by
  apply ((Lp.memLp (localRawFrequency h X₀ R)).norm).mono' (actualLocalizedFrequency_measurable h X₀ R).aestronglyMeasurable
  exact ae_of_all _ (fun ξ=>by
    rw [actualLocalizedFrequency,norm_mul]
    simpa using mul_le_mul_of_nonneg_right (localFrequencyCutoff_norm ξ) (norm_nonneg _))

theorem actualLocalizedFrequency_support (h:FrequencyL2)(X₀ R:ℝ):
    Function.support (actualLocalizedFrequency h X₀ R)⊆Icc (-(3/4):ℝ) (3/4):=by
  intro ξ hξ
  have H:actualLocalCutoff ξ≠0:=fun H=>hξ (by simp [actualLocalizedFrequency,localFrequencyCutoff,H])
  exact Ioo_subset_Icc_self (actualLocalCutoff_support H)

theorem actualLocalizedFrequency_L2_le (h:FrequencyL2)(X₀ R:ℝ):
    ‖(actualLocalizedFrequency_memLp h X₀ R).toLp (actualLocalizedFrequency h X₀ R)‖ ≤ 
      ‖actualSpatialRetain h X₀ R‖:=by
  rw [←Lp.norm_fourier_eq (actualSpatialRetain h X₀ R)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(actualLocalizedFrequency_memLp h X₀ R).coeFn_toLp] with ξ hξ
  rw [hξ,actualLocalizedFrequency,norm_mul]
  simpa using mul_le_mul_of_nonneg_right (localFrequencyCutoff_norm ξ) (norm_nonneg _)

theorem frequencyL2_norm_sq (h:FrequencyL2):‖h‖^2=∫ξ,‖h ξ‖^2:=by
  have H:inner ℂ h h=(‖h‖^2:ℝ):=by exact_mod_cast (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) h)
  rw [MeasureTheory.L2.inner_def] at H
  have hInt:Integrable (fun ξ=>inner ℂ (h ξ) (h ξ)):=
    MeasureTheory.L2.integrable_inner h h
  have hRe: (∫ξ,inner ℂ (h ξ) (h ξ)).re=∫ξ,(inner ℂ (h ξ) (h ξ)).re:=by
    exact (Complex.reCLM.integral_comp_comm hInt).symm
  rw [H] at hRe
  simpa [inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow] using hRe

theorem actualSpatialRetain_energy (h:FrequencyL2)(X₀ R:ℝ):
    ‖actualSpatialRetain h X₀ R‖^2=∫ξ in actualSpatialWindow X₀ R,‖(𝓕⁻ h:FrequencyL2) ξ‖^2:=by
  rw [frequencyL2_norm_sq]
  have he:(fun ξ=>‖actualSpatialRetain h X₀ R ξ‖^2)=ᵐ[volume]
      (actualSpatialWindow X₀ R).indicator (fun ξ=>‖(𝓕⁻ h:FrequencyL2) ξ‖^2):=by
    filter_upwards [actualSpatialRetain_ae h X₀ R] with ξ hξ
    rw [hξ]
    by_cases hx:ξ ∈ actualSpatialWindow X₀ R <;> simp [hx]
  rw [integral_congr_ae he,integral_indicator (actualSpatialWindow_measurable _ _)]

theorem frequencyL2_toLp_energy (h:ℝ → ℂ)(hh:MemLp h 2 volume):
    ‖hh.toLp h‖^2=∫ξ,‖h ξ‖^2:=by
  rw [frequencyL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [hh.coeFn_toLp] with ξ hξ
  rw [hξ]

end R532.CFJLZSelection
