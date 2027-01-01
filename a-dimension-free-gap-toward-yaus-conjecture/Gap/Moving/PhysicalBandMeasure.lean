module

public import Gap.Moving.ActualKeptAngleFubini

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
variable {s ε b M c C T : ℝ} (B : Band hn pair s ε b M c C T)

theorem physicalSphere_measurable (n : ℕ) : MeasurableSet (PhysicalSphere n) :=
  (isClosed_eq continuous_norm continuous_const).measurableSet

def physicalBandLaw := B.law.comap (Subtype.val : PhysicalSphere n → Amb n)

theorem physicalBandLaw_map :
    (physicalBandLaw B).map (Subtype.val : PhysicalSphere n → Amb n) = B.law := by
  unfold physicalBandLaw
  exact (map_comap_subtypeVal (physicalSphere_measurable n) B.law).trans
    (Measure.restrict_eq_self_of_ae_mem (obstacleMeasure_support B.p pair B.u b))

instance physicalBandLaw_finite : IsFiniteMeasure (physicalBandLaw B) := by
  let : IsFiniteMeasure B.law := B.finite
  refine ⟨?_⟩
  calc
    physicalBandLaw B univ = ((physicalBandLaw B).map (Subtype.val : PhysicalSphere n → Amb n)) univ := by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
    _ = B.law univ := by rw [physicalBandLaw_map]
    _ < ⊤ := measure_lt_top _ _

theorem lintegral_physicalBandLaw (G : Amb n → ℝ≥0∞) :
    (∫⁻ x : PhysicalSphere n,G x.val ∂physicalBandLaw B) = ∫⁻ x,G x ∂B.law :=
  ((MeasurableEmbedding.subtypeVal (physicalSphere_measurable n)).lintegral_map (μ := physicalBandLaw B) G).symm.trans
      (congrArg (fun μ => ∫⁻ x,G x ∂μ) (physicalBandLaw_map B))

theorem integral_physicalBandLaw (G : Amb n → ℝ) :
    (∫ x : PhysicalSphere n,G x.val ∂physicalBandLaw B) = ∫ x,G x ∂B.law :=
  ((MeasurableEmbedding.subtypeVal (physicalSphere_measurable n)).integral_map (μ := physicalBandLaw B) G).symm.trans
      (congrArg (fun μ => ∫ x,G x ∂μ) (physicalBandLaw_map B))

end YauGap.Moving
