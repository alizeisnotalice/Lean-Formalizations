module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

open MeasureTheory Filter Set
open scoped Topology

@[expose] public section

namespace YauGap

variable {Γ I : Type*} [TopologicalSpace Γ] [T2Space Γ] [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ]

/-- Compactness produces a probability with all prescribed limiting
continuous moments simultaneously. The moment family need not be countable. -/
theorem compact_probability_moments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopologyEither Γ E]
    {J : Type*} {l : Filter J} [NeBot l]
    (ν : J → ProbabilityMeasure Γ) (moment : I → C(Γ,E)) (M : I → E)
    (hL : ∀ i, Tendsto (fun k ↦ ∫ g, moment i g ∂(ν k : Measure Γ))
      l (𝓝 (M i))) :
    ∃ μ : ProbabilityMeasure Γ, ∀ i, (∫ g, moment i g ∂(μ : Measure Γ)) = M i := by
  obtain ⟨μ, _, hμ⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure Γ))).exists_mapClusterPt
    (u := ν) (f := l) (by simp)
  refine ⟨μ, fun i ↦ ?_⟩
  let φ : ProbabilityMeasure Γ → E := fun μ ↦ ∫ g, moment i g ∂(μ : Measure Γ)
  have hc : Continuous φ := ProbabilityMeasure.continuous_integral_of_compactSpace (moment i)
  rw [MapClusterPt, ClusterPt] at hμ
  have h₁ := hc.continuousAt (x := μ) |>.tendsto.mono_left (inf_le_left (b := Filter.map ν l))
  have h₂ : Tendsto φ (𝓝 μ ⊓ Filter.map ν l) (𝓝 (M i)) := by
    apply Tendsto.mono_left _ inf_le_right
    unfold Tendsto at hL ⊢
    simpa only [Filter.map_map, φ, Function.comp_def] using hL i
  exact tendsto_nhds_unique h₁ h₂

end YauGap
