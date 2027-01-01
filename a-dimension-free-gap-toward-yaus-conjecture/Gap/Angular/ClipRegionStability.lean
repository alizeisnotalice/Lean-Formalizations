module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Filter Set
open scoped Topology

@[expose] public section

namespace YauGap

variable {X J : Type*} [MeasurableSpace X]

/-- Energy missed by approximate clipping regions tends to zero whenever
almost every point of the limiting region is eventually retained. -/
theorem clipRegion_missed_energy_tendsto
    (μ : Measure X) (l : Filter J) [l.IsCountablyGenerated] {S : Set X} (hS : MeasurableSet S)
    (S' : J → Set X) (hS' : ∀ j, MeasurableSet (S' j))
    {q : X → ℝ} (hq : Integrable q μ) (hq0 : 0 ≤ᵐ[μ] q)
    (hRetain : ∀ᵐ x ∂μ, x ∈ S → ∀ᶠ j in l, x ∈ S' j) :
    Tendsto (fun j ↦ ∫ x in S \ S' j, q x ∂μ) l (𝓝 0) := by
  let F (j : J) : X → ℝ := (S \ S' j).indicator q
  have hm (j : J) : AEStronglyMeasurable (F j) μ :=
    (hq.indicator (hS.diff (hS' j))).aestronglyMeasurable
  have hDom (j : J) : ∀ᵐ x ∂μ, ‖F j x‖ ≤ q x := hq0.mono fun x hx ↦ by
    by_cases he : x ∈ S \ S' j
    · simp [F,he,Real.norm_eq_abs,abs_of_nonneg hx]
    · simpa [F,he] using hx
  have hPoint : ∀ᵐ x ∂μ, Tendsto (fun j ↦ F j x) l (𝓝 ((fun _ : X ↦ (0 : ℝ)) x)) := by
    filter_upwards [hRetain] with x hx
    have hev : ∀ᶠ j in l, F j x = 0 := by
      by_cases hxs : x ∈ S
      · filter_upwards [hx hxs] with j hj
        simp [F,hj]
      · exact Eventually.of_forall (fun j ↦ by simp [F,hxs])
    exact tendsto_const_nhds.congr' (hev.mono (fun _ hj ↦ hj.symm))
  have h := tendsto_integral_filter_of_dominated_convergence q
    (Eventually.of_forall hm) (Eventually.of_forall hDom) hq hPoint
  simpa only [F,integral_indicator (hS.diff (hS' _)),integral_zero] using h

theorem clipRegion_energy_le_of_missed (μ : Measure X) {S T : Set X}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {q : X → ℝ}
    (hq : Integrable q μ) (hq0 : 0 ≤ᵐ[μ] q) :
    (∫ x in S, q x ∂μ) ≤ (∫ x in T, q x ∂μ) + ∫ x in S \ T, q x ∂μ := by
  rw [← integral_indicator hS,← integral_indicator hT,← integral_indicator (hS.diff hT),
    ← integral_add (hq.indicator hT) (hq.indicator (hS.diff hT))]
  refine integral_mono_ae (hq.indicator hS) ((hq.indicator hT).add (hq.indicator (hS.diff hT))) ?_
  filter_upwards [hq0] with x hx
  by_cases ht : x ∈ T <;> by_cases hs : x ∈ S <;> simp [ht,hs] <;> exact hx

end YauGap
