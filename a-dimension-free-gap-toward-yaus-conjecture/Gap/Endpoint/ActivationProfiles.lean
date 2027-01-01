module

public import Gap.Endpoint.ActivationCutoffs

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Set
open scoped ContDiff

/-- A smooth square plateau supported on a scalar interval. -/
def activationPlateau (a b c d x : ℝ) : ℝ :=
  (risingCutoff a b x * (1-risingCutoff c d x))^2

theorem activationPlateau_smooth (a b c d : ℝ) : ContDiff ℝ ∞ (activationPlateau a b c d) :=
  ((risingCutoff_smooth a b).mul (contDiff_const.sub (risingCutoff_smooth c d))).pow 2

theorem activationPlateau_between (a b c d x : ℝ) : activationPlateau a b c d x ∈ Icc 0 1 := by
  have h₁ := risingCutoff_nonneg a b x
  have h₂ := risingCutoff_le_one a b x
  have h₃ := risingCutoff_nonneg c d x
  have h₄ := risingCutoff_le_one c d x
  refine ⟨sq_nonneg _,?_⟩
  unfold activationPlateau
  exact pow_le_one₀ (mul_nonneg h₁ (sub_nonneg.mpr h₄))
    ((mul_le_of_le_one_right h₁ (sub_le_self _ h₃)).trans h₂)

theorem activationPlateau_zero_left {a b c d x : ℝ} (hab : a < b) (hx : x ≤ a) :
    activationPlateau a b c d x = 0 := by simp [activationPlateau,risingCutoff_zero hab hx]

theorem activationPlateau_zero_right {a b c d x : ℝ} (hcd : c < d) (hx : d ≤ x) :
    activationPlateau a b c d x = 0 := by simp [activationPlateau,risingCutoff_one hcd hx]

theorem activationPlateau_support {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : activationPlateau a b c d x ≠ 0) : x ∈ Ioo a d :=
  ⟨lt_of_not_ge fun hh => hx (activationPlateau_zero_left hab hh),
    lt_of_not_ge fun hh => hx (activationPlateau_zero_right hcd hh)⟩

theorem activationPlateau_compact {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasCompactSupport (activationPlateau a b c d) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := d))
  intro x hx
  by_contra hn
  obtain ⟨hl,hr⟩ := activationPlateau_support hab hcd hn
  exact hx ⟨hl.le,hr.le⟩

theorem activationPlateau_one {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : activationPlateau a b c d x = 1 := by
  simp [activationPlateau,risingCutoff_one hab hx.1,risingCutoff_zero hcd hx.2]

end YauGap.Endpoint
