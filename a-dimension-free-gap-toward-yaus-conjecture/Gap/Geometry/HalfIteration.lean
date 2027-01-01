module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Iterated positive resolvents and the half-endpoint lower bound -/

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- The scalar telescoping argument for the half-endpoint bound. `b` is the
defect, `d` the round Dirichlet norm squared, `m` the weighted variance,
and `N` the weighted squared mass. -/
theorem half_iteration_lower (b d m N : ℕ → ℝ) {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 < C) (hd : ∀ j, 0 ≤ d j) (hN : ∀ j, 0 ≤ N j)
    (hb : ∀ j, -m j / 2 ≤ b j)
    (hStep : ∀ j, b (j + 1) - t * (d j - d (j + 1)) / 4 ≤ b j)
    (hDec : ∀ j, m (j + 1) ≤ C * (N j - N (j + 1))) :
    -(t * d 0 / 4) ≤ b 0 := by
  have htel : ∀ j, b j - t * (d 0 - d j) / 4 ≤ b 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j hj => linarith [hStep j]
  by_contra! hneg
  let δ := -(2 * (b 0 + t * d 0 / 4)) / C
  have hδ : 0 < δ := div_pos (by linarith) hC
  have hδC : δ * C = -(2 * (b 0 + t * d 0 / 4)) := div_mul_cancel₀ _ hC.ne'
  have hdrop : ∀ j, N (j + 1) ≤ N j - δ := by
    intro j
    have htpos := mul_nonneg ht (hd (j + 1))
    have hm : -(2 * (b 0 + t * d 0 / 4)) ≤ m (j + 1) := by
      linarith only [htel (j + 1), hb (j + 1), htpos]
    have hcomp : C * δ ≤ C * (N j - N (j + 1)) := by
      rw [mul_comm C δ, hδC]
      exact hm.trans (hDec j)
    linarith only [le_of_mul_le_mul_left hcomp hC]
  have hlinear : ∀ j, N j ≤ N 0 - (j : ℝ) * δ := by
    intro j
    induction j with
    | zero => simp
    | succ j hj =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [hdrop j, hj]
  obtain ⟨j, hj⟩ := exists_nat_gt (N 0 / δ)
  have hh := (div_lt_iff₀ hδ).mp hj
  linarith only [hlinear j, hN j, hh]

end YauGap.Geometry
