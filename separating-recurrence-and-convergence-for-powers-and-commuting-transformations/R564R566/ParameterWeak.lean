module
public import Mathlib
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Set Filter Topology TopologicalSpace Function
namespace PTZ.R564R566

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Weak convergence of Hilbert vectors, with the inner product convention of Lean. -/
def WeakVectorTendsto (x : ℕ → E) (y : E) : Prop :=
  ∀ z : E, Tendsto (fun n => ⟪x n, z⟫_ℂ) atTop (𝓝 ⟪y,z⟫_ℂ)

/-- Actual sequential weak compactness via sequential Banach--Alaoglu and Riesz representation. -/
theorem weakVector_subsequence [SeparableSpace E] (x : ℕ → E) (B : ℝ)
    (hB : ∀ n, ‖x n‖ ≤ B) : ∃ y : E, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ‖y‖ ≤ B ∧ WeakVectorTendsto (x ∘ φ) y := by
  let X : ℕ → WeakDual ℂ E := fun n => (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ E (x n)))
  have hX : ∀ n, X n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ E) B := by
    intro n
    change InnerProductSpace.toDual ℂ E (x n) ∈ Metric.closedBall 0 B
    simpa [Metric.mem_closedBall, dist_zero_right] using hB n
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (WeakDual.isSeqCompact_closedBall ℂ E (0 : StrongDual ℂ E) B) hX
  let y : E := (InnerProductSpace.toDual ℂ E).symm (WeakDual.toStrongDual w)
  have hy : InnerProductSpace.toDual ℂ E y = WeakDual.toStrongDual w :=
    (InnerProductSpace.toDual ℂ E).apply_symm_apply _
  refine ⟨y, φ, hφ, ?_, ?_⟩
  · have hh : ‖WeakDual.toStrongDual w‖ ≤ B := by simpa [Metric.mem_closedBall,dist_zero_right] using hw
    rw [←hy] at hh
    simpa using hh
  · intro z
    have he := ((WeakDual.continuous_eval (f:=id) continuous_id z).tendsto w).comp hlim
    change Tendsto (fun n=> X (φ n) z) atTop (𝓝 (w z)) at he
    change Tendsto (fun n=> ⟪x (φ n),z⟫_ℂ) atTop (𝓝 ⟪y,z⟫_ℂ)
    rw [←InnerProductSpace.toDual_apply_apply,hy]
    exact he

/-- Weak lower semicontinuity of norm, directly by testing against the limiting vector. -/
theorem weakVector_norm_bound {x : ℕ → E} {y : E} (hx : WeakVectorTendsto x y)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ᶠ n in atTop, ‖x n‖ ≤ B) : ‖y‖ ≤ B := by
  have hlim := (hx y).norm
  have hm : ∀ᶠ n in atTop, ‖⟪x n,y⟫_ℂ‖ ≤ B*‖y‖ :=
    hb.mono (fun n hn => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  have h := le_of_tendsto hlim hm
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal] at h
  rcases eq_or_lt_of_le (norm_nonneg y) with hz | hz
  · linarith
  · exact le_of_mul_le_mul_right (by simpa [pow_two] using h) hz

end PTZ.R564R566
