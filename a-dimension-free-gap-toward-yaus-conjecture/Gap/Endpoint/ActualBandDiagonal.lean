module

public import Gap.Endpoint.SignedResponses
public import Gap.Endpoint.RetainedBands
public import Gap.Selection.PotentialVanishing

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection
open scoped ContDiff ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem saturationMoment_toReal {τ : Measure Ω} {a : Ω → ℝ} (ha : Measurable a)
    {s : ℝ} (hs : 0 ≤ s) (hI : Integrable (fun x => (a x)^2*min 1 (s*(a x)^2)) τ) :
    (amplitudeSaturationMoment τ a s).toReal = ∫ x, (a x)^2*min 1 (s*(a x)^2) ∂τ := by
  have hφ : Measurable (fun x => ENNReal.ofReal ((a x)^2)) := (ha.pow_const 2).ennreal_ofReal
  have hψ : Measurable (fun x => min 1 (ENNReal.ofReal (s*(a x)^2))) :=
    measurable_const.min ((measurable_const.mul (ha.pow_const 2)).ennreal_ofReal)
  have h0 (x : Ω) : 0 ≤ (a x)^2*min 1 (s*(a x)^2) := by positivity
  unfold amplitudeSaturationMoment
  rw [lintegral_withDensity_eq_lintegral_mul₀ hφ.aemeasurable hψ.aemeasurable]
  have he (x : Ω) :
      ENNReal.ofReal ((a x)^2) * min 1 (ENNReal.ofReal (s*(a x)^2)) =
        ENNReal.ofReal ((a x)^2*min 1 (s*(a x)^2)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_min,ENNReal.ofReal_one]
  change (∫⁻ x, ENNReal.ofReal ((a x)^2)*min 1 (ENNReal.ofReal (s*(a x)^2)) ∂τ).toReal = _
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0),
    ENNReal.toReal_ofReal (integral_nonneg h0)]

/-- The retained positive dyadic bands for actual selected responses, after
one sign choice for each whole weighted probability and an increasing
sequence of input indices. The time horizons are chosen first. -/
theorem actual_retained_band_diagonal (I : ℕ → Input) {B : ℝ} (r : CommonTestResponses I B)
    (T : ℕ → ℝ) (hT : ∀ J, 0 < T J) (estimate : ℕ → ℕ → Prop)
    (hest : ∀ J, ∀ᶠ k in atTop, estimate J k) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ sign : ℕ → ℝ, ∃ hsign : ∀ J, (sign J)^2 = 1,
      ∃ α : ℕ → ℝ, ∃ R : ℕ → Finset ℕ,
      let r' := signedCommonResponses (restrictCommonResponses r hσ) sign hsign
      (∀ J, 0 < α J ∧ α J ≤ 1 ∧ α J/T J ≤ 1/(J+1 : ℝ) ∧ estimate J (σ J)) ∧
      (∀ J, 7 ≤ J →
        (∀ i ∈ R J, r'.s J*(amplitudeLevel i)^2 ≤ α J) ∧
        (1/16 : ℝ≥0∞) ≤ ∑ i ∈ R J, ENNReal.ofReal (amplitudeLevel i)^2*
          (weighted (I (σ J)).ρ)
            {x | r'.a J x ∈ Ico (amplitudeLevel i) (2*amplitudeLevel i)}) := by
  let τ k := weighted (I k).ρ
  let (k : ℕ) : IsProbabilityMeasure (τ k) := (I k).pair.2.2.1.1
  have hNorm (k : ℕ) : ∫⁻ x, ENNReal.ofReal (r.a k x ^ 2) ∂τ k = 1 := by
    have hI : Integrable (fun x => (r.a k x)^2) (τ k) := (I k).pair.2.2.1.integrable
      ((r.smooth k).2.1.continuous.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => sq_nonneg _)]
    change ENNReal.ofReal (massSq (τ k) (r.a k)) = 1
    rw [r.unit_mass k,ENNReal.ofReal_one]
  have hSat : Tendsto (fun k => (amplitudeSaturationMoment (τ k) (r.a k) (r.s k)).toReal)
      atTop (𝓝 0) := by
    have he (k : ℕ) :
        (amplitudeSaturationMoment (τ k) (r.a k) (r.s k)).toReal =
          ∫ x, (r.a k x)^2*min 1 (r.s k*(r.a k x)^2) ∂τ k :=
      saturationMoment_toReal (r.smooth k).2.1.continuous.measurable (r.scale_pos k).le
        ((I k).pair.2.2.1.integrable (((r.smooth k).2.1.continuous.pow 2).mul
          (continuous_const.min (continuous_const.mul ((r.smooth k).2.1.continuous.pow 2)))))
    simp_rw [he]
    exact (commonPotential_vanishes I r).2.2
  obtain ⟨σ,hσ,α,hα⟩ := select_retained_dyadic_diagonal τ r.a
    (fun k => (r.smooth k).2.1.continuous.measurable) r.s T r.scale_pos hT hNorm hSat estimate hest
  have h (J : ℕ) : ∃ sign : ℝ, sign^2=1 ∧ ∃ R : Finset ℕ, 7 ≤ J →
      (∀ i ∈ R, r.s (σ J)*(amplitudeLevel i)^2 ≤ α J) ∧
      (1/16 : ℝ≥0∞) ≤ ∑ i ∈ R, ENNReal.ofReal ((amplitudeLevel i)^2)*
        (τ (σ J)) {x | amplitudeLevel i ≤ sign*r.a (σ J) x ∧ sign*r.a (σ J) x < 2*amplitudeLevel i} := by
    by_cases hJ : 7 ≤ J
    · obtain ⟨sign,hs,R,hR,hM⟩ := (hα J).2.2.2.2 hJ
      exact ⟨sign,by rcases hs with h|h <;> norm_num [h],R,fun _ => ⟨hR,hM⟩⟩
    · exact ⟨1,by norm_num,∅,fun hj => (hJ hj).elim⟩
  choose sign hsign R hR using h
  refine ⟨σ,hσ,sign,hsign,α,R,fun J => ⟨(hα J).1,(hα J).2.1,(hα J).2.2.1,(hα J).2.2.2.1⟩,?_⟩
  intro J hJ
  refine ⟨(hR J hJ).1,?_⟩
  simpa only [signedCommonResponses,restrictCommonResponses,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    mem_Ico,ENNReal.ofReal_pow (amplitudeLevel_pos _).le] using (hR J hJ).2

end YauGap.Endpoint
