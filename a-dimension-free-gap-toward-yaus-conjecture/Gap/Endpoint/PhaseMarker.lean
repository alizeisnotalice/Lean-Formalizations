module

public import Gap.Endpoint.FrequencyAverage
public import Gap.Endpoint.LimitOrder

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The real heat pairing after inserting the resolvent marker. -/
noncomputable def markerPhase (u startMarker endMarker frequency displacement : ℝ) : ℝ :=
  u * (startMarker - endMarker * Real.cos (frequency * displacement))

/-- The nonnegative phase expression against the activated law. -/
noncomputable def activationPhase (u frequency displacement : ℝ) : ℝ :=
  u ^ 2 * (1 - Real.cos (frequency * displacement))

/-- The two marker replacement errors after (P:32). The bound is uniform in
the fixed frequency because only the absolute bounds for cosine are used. -/
theorem abs_markerPhase_sub_activationPhase
    {u startMarker endMarker k z : ℝ} (hu : 0 ≤ u) :
    |markerPhase u startMarker endMarker k z - activationPhase u k z| ≤
      u * |startMarker - endMarker| + 2 * u * |startMarker - u| := by
  have hcosAbs := Real.abs_cos_le_one (k * z)
  have hdiffAbs : |1 - Real.cos (k * z)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (k * z)]
  have hexpand :
      markerPhase u startMarker endMarker k z - activationPhase u k z =
        u * (startMarker - endMarker) * Real.cos (k * z) +
          u * (startMarker - u) * (1 - Real.cos (k * z)) := by
    simp only [markerPhase, activationPhase]
    ring
  rw [hexpand]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg hu]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hcosAbs (mul_nonneg hu (abs_nonneg _))
  · rw [abs_mul, abs_mul, abs_of_nonneg hu]
    calc
      u * |startMarker - u| * |1 - Real.cos (k * z)| ≤ u * |startMarker - u| * 2 :=
        mul_le_mul_of_nonneg_left hdiffAbs (mul_nonneg hu (abs_nonneg _))
      _ = 2 * u * |startMarker - u| := by ring

/-- The marker replacement estimate integrated against the unactivated
heat law. The activation factor occurs exactly once in the marker
expression and exactly twice in the limiting cosine defect. -/
theorem abs_heat_marker_integral_sub_activation
    {Ω : Type*} [MeasurableSpace Ω] (π₀ : Measure Ω)
    (u startMarker endMarker displacement : Ω → ℝ) (k : ℝ)
    (hu : ∀ᵐ p ∂π₀, 0 ≤ u p)
    (hm : Integrable (fun p => markerPhase (u p) (startMarker p) (endMarker p) k (displacement p)) π₀)
    (ha : Integrable (fun p => activationPhase (u p) k (displacement p)) π₀)
    (hs : Integrable (fun p => u p * |startMarker p - endMarker p|) π₀)
    (he : Integrable (fun p => u p * |startMarker p - u p|) π₀) :
    |(∫ p, markerPhase (u p) (startMarker p) (endMarker p) k (displacement p) ∂π₀) -
      ∫ p, activationPhase (u p) k (displacement p) ∂π₀| ≤
      (∫ p, u p * |startMarker p - endMarker p| ∂π₀) +
        2 * ∫ p, u p * |startMarker p - u p| ∂π₀ := by
  let F : Ω → ℝ := fun p => markerPhase (u p) (startMarker p) (endMarker p) k (displacement p)
  let G : Ω → ℝ := fun p => activationPhase (u p) k (displacement p)
  let S : Ω → ℝ := fun p => u p * |startMarker p - endMarker p|
  let E : Ω → ℝ := fun p => u p * |startMarker p - u p|
  change |(∫ p, F p ∂π₀) - ∫ p, G p ∂π₀| ≤ (∫ p, S p ∂π₀) + 2 * ∫ p, E p ∂π₀
  rw [← integral_sub hm ha]
  calc
    |∫ p, (F - G) p ∂π₀| ≤ ∫ p, |(F - G) p| ∂π₀ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := π₀) (F - G))
    _ ≤ ∫ p, S p + 2 * E p ∂π₀ := by
      apply integral_mono_ae (hm.sub ha).abs (hs.add (he.const_mul 2))
      filter_upwards [hu] with p hp
      simpa only [Pi.sub_apply, Pi.add_apply, mul_assoc] using
        (abs_markerPhase_sub_activationPhase (startMarker := startMarker p)
          (endMarker := endMarker p) (k := k) (z := displacement p) hp)
    _ = (∫ p, S p ∂π₀) + 2 * ∫ p, E p ∂π₀ := by
      rw [integral_add hs (he.const_mul 2), integral_const_mul]

/-- An estimate on a regularized marker yields a bound on the true phase
whose input sequence has no regularization parameter. -/
theorem limsup_of_marker_comparison {Δ : Type*} (outer : Filter Δ) [outer.NeBot]
    (actual : ℕ → ℝ≥0∞) (marked error : Δ → ℕ → ℝ≥0∞) {A B : ℝ≥0∞}
    (hpoint : ∀ᶠ δ in outer, ∀ᶠ n in atTop, actual n ≤ marked δ n + error δ n)
    (hmarked : iteratedUpper outer marked ≤ A)
    (herror : iteratedUpper outer error ≤ B) :
    limsup actual atTop ≤ A + B := by
  have hconst : iteratedUpper outer (fun _ => actual) = limsup actual atTop := limsup_const _
  rw [← hconst]
  exact ((iteratedUpper_mono hpoint).trans (iteratedUpper_add_le _ _ _)).trans
    (add_le_add hmarked herror)

end YauGap.Endpoint
