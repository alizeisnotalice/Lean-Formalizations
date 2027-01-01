module

public import Gap.Endpoint.FrequencyAverage
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Set
open scoped ENNReal

/-- The log-time measure in the brackets of Sections 8–10, restricted to the
chosen time interval. Both endpoints match the usual integral over `0 < t < T`
because Lebesgue measure has no atoms. -/
noncomputable def logTime (T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 T)).withDensity (fun t => ENNReal.ofReal t⁻¹)

/-- The scalar pushforward of the weighted log-time heat law. The pair order is
`(y,x)`, the start and end points. The kernel is evaluated in the paper's
order `K(t,x,y)`. The density `u^2 dτ` is the activated initial law. -/
noncomputable def heatDisplacementLaw {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (ω τ : Measure Ω) (K : ℝ → Ω → Ω → ℝ≥0∞)
    (u : ι → ℝ → Ω → ℝ≥0∞) (f : ι → Ω → ℝ) (r : ℝ) : Measure ℝ :=
  ∑ i ∈ indices, weight i •
    Measure.map (fun p : ℝ × (Ω × Ω) => f i p.2.2 - f i p.2.1)
      (((logTime T).prod (τ.prod ω)).withDensity
        (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1 * (u i p.1 p.2.1) ^ 2))

/-- Exact identification of the scalar-law integral with the paper's weighted
heat integral through all times and indices. -/
theorem lintegral_heatDisplacementLaw {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (ω τ : Measure Ω) [SFinite ω] [SFinite τ]
    (K : ℝ → Ω → Ω → ℝ≥0∞) (u : ι → ℝ → Ω → ℝ≥0∞) (f : ι → Ω → ℝ)
    (r : ℝ)
    (hK : Measurable (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1))
    (hu : ∀ i, Measurable (fun p : ℝ × (Ω × Ω) => u i p.1 p.2.1))
    (hf : ∀ i, Measurable (f i)) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂heatDisplacementLaw indices weight T ω τ K u f r =
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, ∫⁻ x,
        K (r * t) x y * (u i t y) ^ 2 * G (f i x - f i y) ∂ω ∂τ ∂logTime T := by
  rw [heatDisplacementLaw, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  have hinc : Measurable (fun p : ℝ × (Ω × Ω) => f i p.2.2 - f i p.2.1) :=
    ((hf i).comp measurable_snd.snd).sub ((hf i).comp measurable_snd.fst)
  have hdensity : Measurable
      (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1 * (u i p.1 p.2.1) ^ 2) :=
    hK.mul ((hu i).pow_const 2)
  have hcomp : Measurable (fun p : ℝ × (Ω × Ω) => G (f i p.2.2 - f i p.2.1)) :=
    hG.comp hinc
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hG hinc,
    lintegral_withDensity_eq_lintegral_mul₀ hdensity.aemeasurable hcomp.aemeasurable,
    lintegral_prod _ (hdensity.mul hcomp).aemeasurable]
  congr 1
  apply lintegral_congr
  intro t
  have hpairs : Measurable
      (fun p : Ω × Ω => K (r * t) p.2 p.1 * (u i t p.1) ^ 2 * G (f i p.2 - f i p.1)) := by
    have hfixed : Measurable (fun p : Ω × Ω => (t, p)) :=
      measurable_const.prodMk measurable_id
    exact (hdensity.mul hcomp).comp hfixed
  exact lintegral_prod _ hpairs.aemeasurable

/-- Scalar heat conserves mass, so the mass of the displacement law is exactly
the mass of the activation in (P:15), before any frequency integration. -/
theorem heatDisplacementLaw_univ_of_ae {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (ω τ : Measure Ω) [SFinite ω] [SFinite τ]
    (K : ℝ → Ω → Ω → ℝ≥0∞) (u : ι → ℝ → Ω → ℝ≥0∞) (f : ι → Ω → ℝ)
    (r : ℝ)
    (hK : Measurable (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1))
    (hu : ∀ i, Measurable (fun p : ℝ × (Ω × Ω) => u i p.1 p.2.1))
    (hf : ∀ i, Measurable (f i))
    (hMass : ∀ᵐ t ∂logTime T, ∀ᵐ y ∂τ, ∫⁻ x, K (r * t) x y ∂ω = 1) :
    heatDisplacementLaw indices weight T ω τ K u f r univ =
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, (u i t y) ^ 2 ∂τ ∂logTime T := by
  have hh := lintegral_heatDisplacementLaw indices weight T ω τ K u f r hK hu hf
    (fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at hh
  refine hh.trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hMass] with t ht
  apply lintegral_congr_ae
  filter_upwards [ht] with y hy
  have hSlice : Measurable (fun x => K (r * t) x y) := by
    have hp : Measurable (fun x : Ω => (t, y, x)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact hK.comp hp
  simp_rw [mul_comm (K (r * t) _ y) ((u i t y) ^ 2)]
  rw [lintegral_const_mul _ hSlice, hy, mul_one]

theorem heatDisplacementLaw_univ {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (ω τ : Measure Ω) [SFinite ω] [SFinite τ]
    (K : ℝ → Ω → Ω → ℝ≥0∞) (u : ι → ℝ → Ω → ℝ≥0∞) (f : ι → Ω → ℝ)
    (r : ℝ)
    (hK : Measurable (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1))
    (hu : ∀ i, Measurable (fun p : ℝ × (Ω × Ω) => u i p.1 p.2.1))
    (hf : ∀ i, Measurable (f i))
    (hMass : ∀ᵐ t ∂logTime T, ∀ y, ∫⁻ x, K (r * t) x y ∂ω = 1) :
    heatDisplacementLaw indices weight T ω τ K u f r univ =
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, (u i t y) ^ 2 ∂τ ∂logTime T :=
  heatDisplacementLaw_univ_of_ae indices weight T ω τ K u f r hK hu hf
    (hMass.mono fun _ ht => Filter.Eventually.of_forall ht)

/-- Identification of the event in (M:28) with its weighted heat-law bracket. -/
theorem heatDisplacementLaw_tail {Ω ι : Type*} [MeasurableSpace Ω]
    (indices : Finset ι) (weight : ι → ℝ≥0∞) (T : ℝ)
    (ω τ : Measure Ω) [SFinite ω] [SFinite τ]
    (K : ℝ → Ω → Ω → ℝ≥0∞) (u : ι → ℝ → Ω → ℝ≥0∞) (f : ι → Ω → ℝ)
    (r : ℝ)
    (hK : Measurable (fun p : ℝ × (Ω × Ω) => K (r * p.1) p.2.2 p.2.1))
    (hu : ∀ i, Measurable (fun p : ℝ × (Ω × Ω) => u i p.1 p.2.1))
    (hf : ∀ i, Measurable (f i)) (d : ℝ) :
    heatDisplacementLaw indices weight T ω τ K u f r {z | d < |z|} =
      ∑ i ∈ indices, weight i * ∫⁻ t, ∫⁻ y, ∫⁻ x,
        K (r * t) x y * (u i t y) ^ 2 *
          (if d < |f i x - f i y| then 1 else 0) ∂ω ∂τ ∂logTime T := by
  let tail : Set ℝ := {z | d < |z|}
  have htail : MeasurableSet tail := measurableSet_lt measurable_const continuous_abs.measurable
  have hmeas : Measurable (tail.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator htail
  have hG := lintegral_heatDisplacementLaw indices weight T ω τ K u f r hK hu hf
    (tail.indicator (fun _ => 1)) hmeas
  rw [lintegral_indicator_const htail, one_mul] at hG
  exact hG

/-- The conclusion of (M:28), with one constant for every tolerance and every
allowed heat fraction. The fixed-frequency assumption is exactly the cosine
bound preceding (M:28); estimates for proving that assumption occur earlier
in Section 10. -/
theorem tolerance_independent_heat_displacement
    (law : ℝ → ℕ → Measure ℝ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    {C exponent : ℝ}
    (hmass : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ n, law r n univ ≤ M)
    (hfreq : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ k : ℝ,
      limsup (fun n => ∫⁻ z, cosineDefect k z ∂law r n) atTop ≤ ENNReal.ofReal (C * r ^ (exponent / 2))) :
    ∀ r, 0 < r → r ≤ 1 / 2 → ∀ d, 0 < d →
      limsup (fun n => law r n {z | d < |z|}) atTop ≤ ENNReal.ofReal ((2 * C) * r ^ (exponent / 2)) := by
  intro r hr hrSize d hd
  have hb := limsup_displacement_of_fixed_frequency (law r) hM (hmass r hr hrSize)
    (hfreq r hr hrSize) hd
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc] at hb
  exact hb

/-- Small-fraction phase estimates suffice for the full range in (M:28):
for the remaining fractions the uniform mass bound controls the same
displacement law. The resulting constant depends on the fixed small-fraction
threshold and the mass bound, and is uniform in every amplitude tolerance. -/
theorem tolerance_independent_heat_displacement_from_small_fractions
    (law : ℝ → ℕ → Measure ℝ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    {C r₀ exponent : ℝ} (hC : 0 ≤ C) (hr₀ : 0 < r₀) (hExp : 0 ≤ exponent)
    (hmass : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ n, law r n univ ≤ M)
    (hfreq : ∀ r, 0 < r → r < r₀ → ∀ k : ℝ,
      limsup (fun n => ∫⁻ z, cosineDefect k z ∂law r n) atTop ≤ ENNReal.ofReal (C * r ^ exponent)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ r, 0 < r → r ≤ 1 / 2 → ∀ d, 0 < d →
      limsup (fun n => law r n {z | d < |z|}) atTop ≤ ENNReal.ofReal (C' * r ^ exponent) := by
  let C' := 1 + 2 * C + M.toReal / r₀ ^ exponent
  have hPow₀ : 0 < r₀ ^ exponent := Real.rpow_pos_of_pos hr₀ _
  have hratio : 0 ≤ M.toReal / r₀ ^ exponent :=
    div_nonneg ENNReal.toReal_nonneg hPow₀.le
  have hC' : 0 < C' := by dsimp [C']; linarith
  refine ⟨C', hC', ?_⟩
  intro r hr hrHalf d hd
  by_cases hSmall : r < r₀
  · have h := limsup_displacement_of_fixed_frequency (law r) hM (hmass r hr hrHalf)
      (hfreq r hr hSmall) hd
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)))
    dsimp [C']
    linarith
  · have hMassTail : limsup (fun n => law r n {z | d < |z|}) atTop ≤ M :=
      limsup_le_of_le (h := Eventually.of_forall fun n =>
        (measure_mono (subset_univ _)).trans (hmass r hr hrHalf n))
    have hPow : r₀ ^ exponent ≤ r ^ exponent := Real.rpow_le_rpow hr₀.le (not_lt.mp hSmall) hExp
    have hBig : M.toReal ≤ C' * r ^ exponent := calc
      M.toReal = (M.toReal / r₀ ^ exponent) * r₀ ^ exponent :=
        (div_mul_cancel₀ _ hPow₀.ne').symm
      _ ≤ (M.toReal / r₀ ^ exponent) * r ^ exponent :=
        mul_le_mul_of_nonneg_left hPow hratio
      _ ≤ C' * r ^ exponent := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
        dsimp [C']
        linarith
    exact hMassTail.trans ((ENNReal.ofReal_toReal hM).symm.le.trans (ENNReal.ofReal_le_ofReal hBig))

end YauGap.Endpoint
