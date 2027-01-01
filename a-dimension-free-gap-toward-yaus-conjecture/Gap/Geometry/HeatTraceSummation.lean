module

public import Mathlib.Analysis.Normed.Group.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Dyadic summation and squared-mass comparison for heat traces -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace YauGap.Geometry

/-- Sum a dyadically improving norm estimate toward a known strong limit. -/
theorem norm_sub_limit_of_geometric_steps {V : Type*} [NormedAddCommGroup V]
    {u : ℕ → V} {u₀ : V} (hu : Tendsto u atTop (𝓝 u₀))
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hq1 : q < 1)
    (hStep : ∀ k, ‖u (k + 1) - u k‖ ≤ a * q ^ k) :
    ‖u₀ - u 0‖ ≤ a / (1 - q) := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hbound : ∀ k, ‖u k - u 0‖ ≤ a / (1 - q) * (1 - q ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      calc
        ‖u (k + 1) - u 0‖ ≤ ‖u (k + 1) - u k‖ + ‖u k - u 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ a * q ^ k + a / (1 - q) * (1 - q ^ k) := add_le_add (hStep k) hk
        _ = a / (1 - q) * (1 - q ^ (k + 1)) := by
          rw [pow_succ]
          field_simp
          ring
  apply le_of_tendsto' ((hu.sub tendsto_const_nhds).norm)
  intro k
  exact (hbound k).trans (mul_le_of_le_one_right (div_nonneg ha hp.le)
    (sub_le_self _ (pow_nonneg hq _)))

/-- The (t^{1/4}) norm estimate follows once the double-time step bound
and strong convergence in the trace space are available. -/
theorem heat_trace_norm_of_double_step {V : Type*} [NormedAddCommGroup V]
    {v : V} {u : ℝ → V} {a : ℝ} (ha : 0 ≤ a)
    (hzero : ∀ t > 0, t ≤ 1 → Tendsto (fun k : ℕ => u (t / 2 ^ k)) atTop (𝓝 v))
    (hstep : ∀ t > 0, t ≤ 1 → ‖u t - u (2 * t)‖ ≤ a * t ^ (1 / 4 : ℝ))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖v - u t‖ ≤ a * t ^ (1 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) := by
  let q := (2 : ℝ) ^ (-1 / 4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have ha' : 0 ≤ a * t ^ (1 / 4 : ℝ) := mul_nonneg ha (Real.rpow_nonneg ht.le _)
  have hb (k : ℕ) : ‖u (t / 2 ^ (k + 1)) - u (t / 2 ^ k)‖ ≤
      (a * t ^ (1 / 4 : ℝ)) * q ^ k := by
    have htk : 0 < t / (2 : ℝ) ^ (k + 1) := by positivity
    have htw : t / (2 : ℝ) ^ (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact ht1.trans (one_le_pow₀ (by norm_num))
    have he := hstep _ htk htw
    have htime : 2 * (t / (2 : ℝ) ^ (k + 1)) = t / 2 ^ k := by rw [pow_succ]; ring
    rw [htime] at he
    have hpow : (t / (2 : ℝ) ^ (k + 1)) ^ (1 / 4 : ℝ) =
        (t ^ (1 / 4 : ℝ) * q ^ k) * q := by
      rw [Real.div_rpow ht.le (show 0 ≤ (2 : ℝ) ^ (k + 1) by positivity),
        div_eq_mul_inv, ← Real.rpow_neg (show 0 ≤ (2 : ℝ) ^ (k + 1) by positivity),
        ← Real.rpow_natCast_mul (show 0 ≤ (2 : ℝ) by norm_num)]
      have hneg : -(1 / 4 : ℝ) = -1 / 4 := by ring
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hneg,
        Real.rpow_add (show 0 < (2 : ℝ) by norm_num),
        Real.rpow_natCast_mul (show 0 ≤ (2 : ℝ) by norm_num), mul_assoc]
      rw [← Real.rpow_natCast_mul (show 0 ≤ (2 : ℝ) by norm_num), mul_comm (k : ℝ),
        Real.rpow_mul_natCast (show 0 ≤ (2 : ℝ) by norm_num)]
    rw [hpow] at he
    have hnonneg : 0 ≤ a * (t ^ (1 / 4 : ℝ) * q ^ k) := by positivity
    have hle := mul_le_of_le_one_right hnonneg hq1.le
    nlinarith only [he, hle]
  have h := norm_sub_limit_of_geometric_steps (hzero t ht ht1) ha' hq hq1 hb
  simpa only [pow_zero, div_one] using h

/-- If `M` is the mass after transporting the measure and `u` is the
heat-smoothed test, Jensen's nonnegative defect and the trace approximation
control the original squared-mass comparison. -/
theorem heat_trace_square_mass {V : Type*} [NormedAddCommGroup V]
    (u v : V) {M e : ℝ} (hvar₀ : 0 ≤ M - ‖u‖ ^ 2) (hvar : M - ‖u‖ ^ 2 ≤ e) :
    |M - ‖v‖ ^ 2| ≤ e + (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hdiff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
    rw [show ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ + ‖v‖) * (‖u‖ - ‖v‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le u v) (by positivity)
  calc
    _ = |(M - ‖u‖ ^ 2) + (‖u‖ ^ 2 - ‖v‖ ^ 2)| := by ring_nf
    _ ≤ |M - ‖u‖ ^ 2| + |‖u‖ ^ 2 - ‖v‖ ^ 2| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg hvar₀]; exact add_le_add hvar hdiff

end YauGap.Geometry
