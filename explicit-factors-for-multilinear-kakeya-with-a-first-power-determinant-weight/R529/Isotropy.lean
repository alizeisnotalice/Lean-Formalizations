module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The scalar spectral calculation used in the radial-isotropy update.

This file deliberately separates the finite-dimensional linear-algebra
step from the measure-theoretic construction of the moment matrix.  The
input `t i` is the spectrum of `D M`: it is nonnegative and has mean one.
The update has spectrum `(1 + t i) / 2`.
-/

namespace R529

open scoped BigOperators
open MeasureTheory

variable {D : Type*} [Fintype D]

noncomputable def defect (x : ℝ) : ℝ := x - 1 - Real.log x

theorem defect_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ defect x := by
  dsimp [defect]
  linarith [Real.log_le_sub_one_of_pos hx]

theorem log_increment_le {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    Real.log x - Real.log a ≤ x - a := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hx0 : 0 < x := lt_of_lt_of_le ha0 hx
  rw [← Real.log_div hx0.ne' ha0.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 ha0)
  have hdiv : x / a - 1 ≤ x - a := by
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx
    calc
      x / a - 1 = (x - a) / a := by field_simp
      _ ≤ x - a := (div_le_iff₀ ha0).mpr (by nlinarith)
  exact hlog.trans hdiv

theorem defect_large {x : ℝ} (hx : (3 : ℝ) / 2 ≤ x) :
    (1 : ℝ) / 2 - Real.log ((3 : ℝ) / 2) ≤ defect x := by
  have hthree : (1 : ℝ) ≤ 3 / 2 := by norm_num
  have hlog := log_increment_le hthree hx
  dsimp [defect]
  linarith

theorem update_mean_one (t : D → ℝ)
    (hsum : ∑ i, t i = Fintype.card D) :
    ∑ i, (1 + t i) / 2 = Fintype.card D := by
  rw [show (fun i => (1 + t i) / 2) = fun i => (1 + t i) * ((1 : ℝ) / 2) by
    funext i; ring]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, hsum]
  have hones : (∑ i : D, (1 : ℝ)) = Fintype.card D := by simp
  rw [hones]
  ring

theorem update_positive (t : D → ℝ) (ht : ∀ i, 0 ≤ t i) (i : D) :
    0 < (1 + t i) / 2 := by
  nlinarith [ht i]

theorem defect_sum_nonneg (lamb : D → ℝ) (hpos : ∀ i, 0 < lamb i) :
    0 ≤ ∑ i, defect (lamb i) := by
  exact Finset.sum_nonneg fun i _ => defect_nonneg (hpos i)

theorem defect_sum_large (lamb : D → ℝ) (hpos : ∀ i, 0 < lamb i)
    (i : D) (hi : (3 : ℝ) / 2 ≤ lamb i) :
    (1 : ℝ) / 2 - Real.log ((3 : ℝ) / 2) ≤ ∑ j, defect (lamb j) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, defect (lamb j) := by
    exact Finset.sum_nonneg fun j hj => defect_nonneg (hpos j)
  have hmain := defect_large hi
  linarith

/--
An abstract termination principle for the exact-integral radial iteration.
`P k` is the logarithmic potential.  In an actual matrix iteration,
`unfinished k` says that the covariance bound has not yet been met and
`delta` is supplied by `defect_sum_large` after diagonalising the update.
-/
theorem radial_iteration_stops
    (P : ℕ → ℝ) (unfinished : ℕ → Prop) (delta lower upper : ℝ)
    (hdelta : 0 < delta) (hlower : ∀ k, lower ≤ P k)
    (hupper : P 0 ≤ upper)
    (hstep : ∀ k, unfinished k → P (k + 1) ≤ P k - delta)
    {N : ℕ} (hN : upper < lower + N * delta) :
    ∃ k ≤ N, ¬ unfinished k := by
  by_contra hnone
  have h : ∀ k ≤ N, unfinished k := by
    intro k hk
    by_contra hfinished
    exact hnone ⟨k, hk, hfinished⟩
  have hdrop : ∀ k : ℕ, k ≤ N → P k ≤ P 0 - k * delta := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        P (k + 1) ≤ P k - delta := hstep k (h k (Nat.le_trans (Nat.le_succ k) hk))
        _ ≤ (P 0 - k * delta) - delta := by linarith [ih (Nat.le_trans (Nat.le_succ k) hk)]
        _ = P 0 - ((k : ℝ) + 1) * delta := by ring
        _ = P 0 - ↑(k + 1) * delta := by rw [Nat.cast_add, Nat.cast_one]
  have hPN := hdrop N le_rfl
  have hLP := hlower N
  have : lower ≤ upper - N * delta := by linarith
  linarith

/-- The uniform drop before division by the spectral dimension. -/
theorem radial_gap_pos : 0 < (1 : ℝ) / 2 - Real.log (3 / 2) := by
  have h := Real.log_lt_sub_one_of_pos (x := (3 : ℝ) / 2) (by norm_num) (by norm_num)
  linarith

/-- The normalized trace of the inverse update times the covariance is at most one. -/
theorem update_trace_le_one [Nonempty D] (t : D → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i = Fintype.card D) :
    (∑ i, 2 * t i / (1 + t i)) / Fintype.card D ≤ 1 := by
  have hD : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hD).2
  rw [one_mul, ← update_mean_one t hsum]
  apply Finset.sum_le_sum
  intro i _
  apply (div_le_iff₀ (by linarith [ht i] : 0 < 1 + t i)).2
  nlinarith [sq_nonneg (t i - 1)]

/-- The determinant contribution, expressed as the sum of logarithmic defects. -/
theorem log_update_product (t : D → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hsum : ∑ i, t i = Fintype.card D) :
    Real.log (∏ i, (1 + t i) / 2) = -(∑ i, defect ((1 + t i) / 2)) := by
  rw [Real.log_prod (fun i _ => (update_positive t ht i).ne')]
  simp only [defect, Finset.sum_sub_distrib, update_mean_one t hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, sub_self, zero_sub, neg_neg]

/-- The logarithmic integral is nonpositive when the positive integrand
has average at most one. -/
theorem integral_log_le_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (q : X → ℝ)
    (hq : Integrable q μ) (hlog : Integrable (fun x => Real.log (q x)) μ)
    (hpos : ∀ᵐ x ∂μ, 0 < q x) (havg : (∫ x, q x ∂μ) ≤ 1) :
    (∫ x, Real.log (q x) ∂μ) ≤ 0 := by
  have hbound : (∫ x, Real.log (q x) ∂μ) ≤ ∫ x, q x - 1 ∂μ :=
    integral_mono_ae hlog (hq.sub (integrable_const 1))
      (hpos.mono fun _ hx => Real.log_le_sub_one_of_pos hx)
  have hone : (∫ _ : X, (1 : ℝ) ∂μ) = 1 := by simp
  rw [integral_sub hq (integrable_const 1), hone] at hbound
  exact hbound.trans (sub_nonpos.mpr havg)

/--
Exact-integral termination in spectral coordinates. The trace identity
identifies the integral of the quadratic-form ratio, and the potential
identity identifies the logarithmic integral and the determinant term.
-/
theorem spectral_radial_iteration_stops [Nonempty D]
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (t : ℕ → D → ℝ) (q : ℕ → X → ℝ) (P : ℕ → ℝ) (lower : ℝ)
    (ht : ∀ k i, 0 ≤ t k i) (hmean : ∀ k, ∑ i, t k i = Fintype.card D)
    (hq : ∀ k, Integrable (q k) μ)
    (hlog : ∀ k, Integrable (fun x => Real.log (q k x)) μ)
    (hpos : ∀ k, ∀ᵐ x ∂μ, 0 < q k x)
    (htrace : ∀ k, (∫ x, q k x ∂μ) =
      (∑ i, 2 * t k i / (1 + t k i)) / Fintype.card D)
    (hstep : ∀ k, P (k + 1) =
      P k + (∫ x, Real.log (q k x) ∂μ) +
        Real.log (∏ i, (1 + t k i) / 2) / Fintype.card D)
    (hlower : ∀ k, lower ≤ P k) {N : ℕ}
    (hN : P 0 < lower + N *
      (((1 : ℝ) / 2 - Real.log (3 / 2)) / Fintype.card D)) :
    ∃ k ≤ N, ∀ i, t k i ≤ 2 := by
  let δ := (((1 : ℝ) / 2 - Real.log (3 / 2)) / Fintype.card D)
  have hD : (0 : ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hdrop : ∀ k, (∃ i, 2 < t k i) → P (k + 1) ≤ P k - δ := by
    rintro k ⟨i, hi⟩
    have hqk := integral_log_le_zero (q k) (hq k) (hlog k) (hpos k)
      ((htrace k).trans_le (update_trace_le_one (t k) (ht k) (hmean k)))
    have hs := defect_sum_large (fun j => (1 + t k j) / 2)
      (update_positive (t k) (ht k)) i (by linarith)
    rw [hstep, log_update_product (t k) (ht k) (hmean k)]
    have hdet := div_le_div_of_nonneg_right (neg_le_neg hs) hD.le
    rw [neg_div]
    rw [neg_div,neg_div] at hdet
    change -((∑ j, defect ((1 + t k j) / 2)) / (Fintype.card D : ℝ)) ≤ -δ at hdet
    linarith
  obtain ⟨k, hk, hd⟩ :=
    radial_iteration_stops P (fun k => ∃ i, 2 < t k i) δ lower (P 0)
      (div_pos radial_gap_pos hD) hlower le_rfl hdrop hN
  exact ⟨k, hk, fun i => le_of_not_gt (fun hi => hd ⟨i, hi⟩)⟩

end R529
