module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
  The calculus assembly used in the exponent comparison in round 552.

  If `M(p)` is the reciprocal extremal value, the paper's normalized
  point-evaluation constant is `(b(p) * M(p))⁻¹`, where
  `b(p) = 1 + n*p/2`.  This file proves the exact derivative conversion
  and strict antitonicity on the exponent range of the theorem.  It deliberately does
  not assert the analytic inequality for the circle extremal; that is
  the remaining analytic input recorded in `SCOPE.md`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace R552

def denominator (n : ℝ) (M : ℝ → ℝ) (p : ℝ) : ℝ := (1 + n * p / 2) * M p

def normalized (n : ℝ) (M : ℝ → ℝ) (p : ℝ) : ℝ := (denominator n M p)⁻¹

theorem hasDerivAt_denominator {n p m : ℝ} {M : ℝ → ℝ}
    (hM : HasDerivAt M m p) :
    HasDerivAt (denominator n M) ((n / 2) * M p + (1 + n * p / 2) * m) p := by
  have hb : HasDerivAt (fun x : ℝ => 1 + n * x / 2) (n / 2) p := by
    convert (hasDerivAt_const p (1 : ℝ)).add
      (((hasDerivAt_const p n).mul (hasDerivAt_id p)).div_const (2 : ℝ)) using 1
    all_goals first | rfl | (funext x; simp; ring) | ring
  unfold denominator
  exact hb.mul hM

theorem hasDerivAt_normalized {n p m : ℝ} {M : ℝ → ℝ}
    (hM : HasDerivAt M m p)
    (hden : denominator n M p ≠ 0) :
    HasDerivAt (normalized n M)
      (-((n / 2) * M p + (1 + n * p / 2) * m) / (denominator n M p)^2) p := by
  unfold normalized
  exact (hasDerivAt_denominator hM).inv hden

theorem normalized_deriv_neg {n p m : ℝ} {M : ℝ → ℝ}
    (hM : HasDerivAt M m p)
    (hden_pos : 0 < denominator n M p)
    (hpositive : 0 < (n / 2) * M p + (1 + n * p / 2) * m) :
    deriv (normalized n M) p < 0 := by
  rw [(hasDerivAt_normalized hM hden_pos.ne').deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpositive) (sq_pos_of_pos hden_pos)

theorem strictAntiOn_normalized_of_deriv_condition {n : ℝ} {M M' : ℝ → ℝ}
    (hcontinuous : ContinuousOn M (Set.Ici 1))
    (hM : ∀ p > 1, HasDerivAt M (M' p) p)
    (hden_pos : ∀ p ≥ 1, 0 < denominator n M p)
    (hpositive : ∀ p > 1, 0 < (n / 2) * M p + (1 + n * p / 2) * M' p) :
    StrictAntiOn (normalized n M) (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (1 : ℝ))
  · have hb : Continuous (fun p : ℝ => 1 + n * p / 2) := by fun_prop
    have hden : ContinuousOn (denominator n M) (Set.Ici 1) :=
      hb.continuousOn.mul hcontinuous
    exact hden.inv₀ fun p hp => (hden_pos p hp).ne'
  · rw [interior_Ici]
    intro p hp
    exact normalized_deriv_neg (hM p hp) (hden_pos p hp.le) (hpositive p hp)

theorem normalized_at_two {n : ℝ} {M : ℝ → ℝ}
    (hn : n ≠ -1) (hM : M 2 = (n + 1)⁻¹) :
    normalized n M 2 = 1 := by
  have hne : n + 1 ≠ 0 := by
    intro h
    apply hn
    linarith
  unfold normalized denominator
  rw [hM]
  have hb : 1 + n * 2 / 2 = n + 1 := by ring
  rw [hb]
  rw [mul_inv_cancel₀ hne]
  exact inv_one

theorem one_lt_normalized_of_lt_two {n p : ℝ} {M : ℝ → ℝ}
    (hanti : StrictAntiOn (normalized n M) (Set.Ici 1))
    (h2 : normalized n M 2 = 1)
    (hp₁ : 1 ≤ p) (hp₂ : p < 2) : 1 < normalized n M p := by
  rw [← h2]
  exact hanti hp₁ (by norm_num) hp₂

theorem normalized_lt_one_of_two_lt {n p : ℝ} {M : ℝ → ℝ}
    (hanti : StrictAntiOn (normalized n M) (Set.Ici 1))
    (h2 : normalized n M 2 = 1)
    (hp : 2 < p) : normalized n M p < 1 := by
  rw [← h2]
  exact hanti (show (2:ℝ) ∈ Set.Ici 1 by norm_num) (show p ∈ Set.Ici 1 from by change 1≤p; linarith) hp

end R552
