module

public import Gap.Recovery.ShortTimeChargeRecovery
public import Gap.Recovery.ClippedDisagreement

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace TensorProduct

variable {n : ℕ}

/-- The finite-time estimate behind (M:36), with the actual gradient
exception set and the actual local potential in the fixed bivectors. -/
theorem actual_observed_clipped_cancellation (hn : 0 < n)
    {f j β : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (hj : ContDiff ℝ ∞ j) (hβ : ContDiff ℝ ∞ β)
    (ν : Measure (Amb n)) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n)
    (hβBounds : ∀ᵐ x ∂ν, 0 ≤ β x ∧ β x ≤ 1)
    {t s K ε : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hεK : ε ≤ K/2) :
    let z := fun x => (Real.sqrt t/s) • sphereBivector n x (gradS j x)
    let y₀ := fun x => Real.sqrt t • sphereBivector n x (gradS f x) - z x
    let Y := fun x => β x • radialDetector K (y₀ x)
    let B := {x | β x ≠ 1} ∪ {x | ε < Real.sqrt t*‖gradS f x‖}
    (∫ x, ‖Y x+z x‖ ∂ν) ≤ ε*ν.real univ + (10/K)*(∫ x, ‖z x‖^2 ∂ν) +
      (2*K)*ν.real B + Real.sqrt (ν.real B)*Real.sqrt (∫ x, ‖z x‖^2 ∂ν) := by
  let z := fun x => (Real.sqrt t/s) • sphereBivector n x (gradS j x)
  let y₀ := fun x => Real.sqrt t • sphereBivector n x (gradS f x) - z x
  let B := {x | β x ≠ 1} ∪ {x | ε < Real.sqrt t*‖gradS f x‖}
  have hz : Continuous z := (sphereBivector_continuous continuous_id (contDiff_gradS hj).continuous).const_smul (Real.sqrt t/s)
  have hy : Continuous y₀ := ((sphereBivector_continuous continuous_id
    (contDiff_gradS hf).continuous).const_smul (Real.sqrt t)).sub hz
  have hB : MeasurableSet B :=
    ((isClosed_eq hβ.continuous continuous_const).measurableSet.compl).union
      (measurableSet_lt measurable_const (continuous_const.mul (contDiff_gradS hf).continuous.norm).measurable)
  have hEg : ∀ᵐ x ∂ν, x ∉ B → β x = 1 ∧ ‖y₀ x+z x‖ ≤ ε := by
    filter_upwards [hν] with x hx hxb
    have hA : β x = 1 ∧ Real.sqrt t*‖gradS f x‖ ≤ ε := by
      simpa only [B,mem_union,not_or,mem_ofPred_eq,not_not,not_lt] using hxb
    refine ⟨hA.1,?_⟩
    have ht₀ : ⟪gradS f x,x⟫_ℝ = 0 := proj_tangent hn hx _
    have hEq : ‖sphereBivector n x (gradS f x)‖ = ‖gradS f x‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sphereBivector_norm_sq_tangent hn hx ht₀)
    change ‖Real.sqrt t • sphereBivector n x (gradS f x) - z x + z x‖ ≤ ε
    rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),hEq]
    exact hA.2
  exact charge_clipped_cancellation ν hB hβ.continuous.aestronglyMeasurable
    hy.aestronglyMeasurable (memLp_roundSupport hν hz) hβBounds hK hε hεK hEg

end YauGap.Recovery
