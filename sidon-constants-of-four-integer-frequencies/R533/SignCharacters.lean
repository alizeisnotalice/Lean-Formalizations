module

public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
  The elementary part of the real-sign argument for the spectra `0136`
  and `0236`.  A translation on the circle is an isometry of the
  sup norm.  At the two real characters of the circle it produces the
  displayed real sign patterns. The two-point functional is also used
  in `R533.SignUpper` for the uniform bound over all real signs.
-/

namespace R533

open Complex Real

def p0136 (a b c d z : ℂ) : ℂ := a + b * z + c * z ^ 3 + d * z ^ 6

def p0236 (a b c d z : ℂ) : ℂ := a + b * z ^ 2 + c * z ^ 3 + d * z ^ 6

def CircleBound (P : ℂ → ℂ) (M : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ‖P z‖ ≤ M

/-- The symmetric two-point functional used by the real-sign argument. -/
noncomputable def realSymmetricCombo (P : ℂ → ℂ) (u z : ℂ) : ℂ :=
  (u * P z + (starRingEnd ℂ u) * P (starRingEnd ℂ z)) / 2

theorem realSymmetricCombo_bound (P : ℂ → ℂ) (M : ℝ)
    (hP : CircleBound P M) (u z : ℂ) (hz : ‖z‖ = 1) :
    ‖realSymmetricCombo P u z‖ ≤ ‖u‖ * M := by
  have hz' : ‖starRingEnd ℂ z‖ = 1 := by
    rw [Complex.norm_conj]
    exact hz
  have h₁ : ‖u * P z‖ ≤ ‖u‖ * M := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hP z hz) (norm_nonneg _)
  have h₂ : ‖(starRingEnd ℂ u) * P (starRingEnd ℂ z)‖ ≤ ‖u‖ * M := by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hP (starRingEnd ℂ z) hz') (norm_nonneg _)
  calc
    ‖realSymmetricCombo P u z‖ =
        ‖u * P z + (starRingEnd ℂ u) * P (starRingEnd ℂ z)‖ / 2 := by
          rw [realSymmetricCombo, norm_div]
          norm_num
    _ ≤ (‖u * P z‖ + ‖(starRingEnd ℂ u) * P (starRingEnd ℂ z)‖) / 2 :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (‖u‖ * M + ‖u‖ * M) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
    _ = ‖u‖ * M := by ring

theorem real_sign_from_combo (P : ℂ → ℂ) (M : ℝ) (u z q : ℂ)
    (hP : CircleBound P M) (hz : ‖z‖ = 1)
    (hq : q = realSymmetricCombo P u z) : ‖q‖ ≤ ‖u‖ * M := by
  rw [hq]
  exact realSymmetricCombo_bound P M hP u z hz

theorem circleBound_at (P : ℂ → ℂ) (M : ℝ)
    (hP : CircleBound P M) (z : ℂ) (hz : ‖z‖ = 1) : ‖P z‖ ≤ M :=
  hP z hz

theorem p0136_at_one (a b c d : ℂ) :
    p0136 a b c d 1 = a + b + c + d := by
  simp [p0136]

theorem p0136_at_neg_one (a b c d : ℂ) :
    p0136 a b c d (-1) = a - b - c + d := by
  norm_num [p0136]
  ring

theorem p0236_at_one (a b c d : ℂ) :
    p0236 a b c d 1 = a + b + c + d := by
  simp [p0236]

theorem p0236_at_neg_one (a b c d : ℂ) :
    p0236 a b c d (-1) = a + b - c + d := by
  norm_num [p0236]
  ring

theorem p0136_real_character_bounds (a b c d : ℂ) (M : ℝ)
    (h : CircleBound (p0136 a b c d) M) :
    ‖a + b + c + d‖ ≤ M ∧ ‖a - b - c + d‖ ≤ M := by
  constructor
  · rw [← p0136_at_one]
    exact circleBound_at _ _ h 1 (by norm_num)
  · rw [← p0136_at_neg_one]
    exact circleBound_at _ _ h (-1) (by norm_num)

theorem p0236_real_character_bounds (a b c d : ℂ) (M : ℝ)
    (h : CircleBound (p0236 a b c d) M) :
    ‖a + b + c + d‖ ≤ M ∧ ‖a + b - c + d‖ ≤ M := by
  constructor
  · rw [← p0236_at_one]
    exact circleBound_at _ _ h 1 (by norm_num)
  · rw [← p0236_at_neg_one]
    exact circleBound_at _ _ h (-1) (by norm_num)

theorem p0136_global_sign_character_bounds (a b c d : ℂ) (M : ℝ)
    (h : CircleBound (p0136 a b c d) M) :
    ‖-a - b - c - d‖ ≤ M ∧ ‖-a + b + c - d‖ ≤ M := by
  obtain ⟨h₁, h₂⟩ := p0136_real_character_bounds a b c d M h
  constructor
  · rw [show -a - b - c - d = -(a + b + c + d) by ring, norm_neg]
    exact h₁
  · rw [show -a + b + c - d = -(a - b - c + d) by ring, norm_neg]
    exact h₂

theorem p0236_global_sign_character_bounds (a b c d : ℂ) (M : ℝ)
    (h : CircleBound (p0236 a b c d) M) :
    ‖-a - b - c - d‖ ≤ M ∧ ‖-a - b + c - d‖ ≤ M := by
  obtain ⟨h₁, h₂⟩ := p0236_real_character_bounds a b c d M h
  constructor
  · rw [show -a - b - c - d = -(a + b + c + d) by ring, norm_neg]
    exact h₁
  · rw [show -a - b + c - d = -(a + b - c + d) by ring, norm_neg]
    exact h₂

end R533
