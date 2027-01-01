module

public import Gap.Moving.Scale
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory
open scoped BigOperators

/-- Positive common source W in Proposition 8.3. -/
def commonWeight {M ι : Type*} (I : Finset ι) (c b : ι → ℝ) (u : ι → M → ℝ)
    (x : M) : ℝ :=
  ∑ i ∈ I, c i * Moving.obstacleWeight (b i) (u i) x

/-- Time-dependent positive correction to the common source. -/
def commonCorrection {M ι : Type*} (I : Finset ι) (c C θ : ι → ℝ)
    (Sabs : ι → ℝ → M → ℝ) (l : ℝ) (x : M) : ℝ :=
  ∑ i ∈ I, c i * Moving.auxiliaryWeight (C i) (θ i) (Sabs i) l x

/-- The averaged scale of the common source, using the saturation of §7. -/
def commonScale {M ι : Type*} [MeasurableSpace M]
    (I : Finset ι) (c b C θ : ι → ℝ) (u : ι → M → ℝ)
    (Sabs : ι → ℝ → M → ℝ) (ω : Measure M) (ρ : M → ℝ)
    (kernel : ℝ → M → M → ℝ) (s U : ℝ) (saturation : ℝ → ℝ)
    (t : ℝ) (x : M) : ℝ :=
  Moving.movingScale s U saturation
    (Moving.heatDensity ω ρ (commonWeight I c b u)
      (commonCorrection I c C θ Sabs) kernel) t x

/-- The Fisher quotient inequality for a finite sum of nonnegative weights.
Zero components are interpreted as in the paper. The bound is independent
of the number of terms. -/
theorem common_fisher {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Finset ι) (c W : ι → ℝ) (z : ι → V)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hW : ∀ i ∈ I, 0 ≤ W i)
    (hZero : ∀ i ∈ I, W i = 0 → z i = 0) :
    ‖∑ i ∈ I, c i • z i‖ ^ 2 / (∑ i ∈ I, c i * W i) ≤
      ∑ i ∈ I, c i * (‖z i‖ ^ 2 / W i) := by
  have hNonneg : ∀ i ∈ I, 0 ≤ c i * (‖z i‖ ^ 2 / W i) :=
    fun i hi => mul_nonneg (hc i hi) (div_nonneg (sq_nonneg _) (hW i hi))
  have hMul : ∀ i ∈ I, (c i * ‖z i‖) ^ 2 ≤
      (c i * W i) * (c i * (‖z i‖ ^ 2 / W i)) := by
    intro i hi
    by_cases hw : W i = 0
    · simp [hw, hZero i hi hw]
    · apply le_of_eq
      field_simp
  have hSum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul I
    (fun i hi => mul_nonneg (hc i hi) (hW i hi)) hNonneg hMul
  have hTriangle := norm_sum_le I (fun i => c i • z i)
  have hTriangle' : ‖∑ i ∈ I, c i • z i‖ ≤ ∑ i ∈ I, c i * ‖z i‖ := by
    convert hTriangle using 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc i hi)]
  apply div_le_of_le_mul₀
    (Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) (hW i hi))
    (Finset.sum_nonneg hNonneg)
  rw [mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hTriangle' 2).trans hSum

/-- Differential inequality (M.5) for a finite common weight from its
componentwise versions, with the favourable derivative term preserved. -/
theorem common_differential_inequality
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Finset ι) (c W Lw H : ι → ℝ) (z : ι → V) (l κ : ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i) (hW : ∀ i ∈ I, 0 ≤ W i)
    (hZero : ∀ i ∈ I, W i = 0 → z i = 0) (hκ : 0 ≤ κ)
    (hSingle : ∀ i ∈ I,
      Lw i ≤ W i / (400 * l) + l ^ 3 * H i - κ * (‖z i‖ ^ 2 / W i)) :
    (∑ i ∈ I, c i * Lw i) ≤
      (∑ i ∈ I, c i * W i) / (400 * l) + l ^ 3 * (∑ i ∈ I, c i * H i) -
      κ * (‖∑ i ∈ I, c i • z i‖ ^ 2 / (∑ i ∈ I, c i * W i)) := by
  calc
    _ ≤ ∑ i ∈ I, c i * (W i / (400 * l) + l ^ 3 * H i - κ * (‖z i‖ ^ 2 / W i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hSingle i hi) (hc i hi)
    _ = (∑ i ∈ I, c i * W i) / (400 * l) + l ^ 3 * (∑ i ∈ I, c i * H i) -
        κ * (∑ i ∈ I, c i * (‖z i‖ ^ 2 / W i)) := by
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum, div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm]
    _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (common_fisher I c W z hc hW hZero) hκ) _

end YauGap.Recovery
