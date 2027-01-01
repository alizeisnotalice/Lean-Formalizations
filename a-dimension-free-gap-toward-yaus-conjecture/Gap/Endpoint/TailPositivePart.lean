module

public import Gap.Angular.ClippingMajorantBudget
public import Gap.Endpoint.ActualSignedObstacle

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Moving Selection Geometry InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

private def smoothPart (ε c x : ℝ) : ℝ :=
  (Real.sqrt ((x-c)^2+ε^2)+(x-c))/2

private theorem smoothPart_smooth {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ContDiff ℝ ∞ (smoothPart ε c) :=
  ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
    (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg (x-c)) (sq_pos_of_pos hε)).ne')
    |>.add (contDiff_id.sub contDiff_const)).div_const 2

private theorem smoothPart_hasDerivAt {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    HasDerivAt (smoothPart ε c) (((x-c)/Real.sqrt ((x-c)^2+ε^2)+1)/2) x := by
  have h : 0 < (x-c)^2+ε^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε)
  have hh := (Real.hasDerivAt_sqrt h.ne').comp x
    ((((hasDerivAt_id x).sub_const c).pow 2).add_const (ε^2))
  have hm := (hh.add ((hasDerivAt_id x).sub_const c)).div_const 2
  convert hm using 1
  · rfl
  · have hS := (Real.sqrt_pos_of_pos h).ne'
    norm_num [id]
    field_simp

private theorem smoothPart_bound {ε c x : ℝ} (hε : 0 < ε) :
    max (x-c) 0 ≤ smoothPart ε c x ∧ smoothPart ε c x ≤ max (x-c) 0 + ε/2 := by
  let z := x-c
  have h₁ : |z| ≤ Real.sqrt (z^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs z]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h₂ : Real.sqrt (z^2+ε^2) ≤ |z|+ε := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [sq_abs z,mul_nonneg (abs_nonneg z) hε.le]
  have hMax : (|z|+z)/2 = max z 0 := by
    rcases le_or_gt 0 z with h|h
    · rw [abs_of_nonneg h,max_eq_left h]
      ring
    · rw [abs_of_neg h,max_eq_right h.le]
      ring
  change max z 0 ≤ (Real.sqrt (z^2+ε^2)+z)/2 ∧
    (Real.sqrt (z^2+ε^2)+z)/2 ≤ max z 0+ε/2
  rw [← hMax]
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem smoothPart_derivative_abs {ε : ℝ} (hε : 0 < ε) (c x : ℝ) :
    |deriv (smoothPart ε c) x| ≤ 1 := by
  rw [(smoothPart_hasDerivAt hε c x).deriv]
  let z := x-c
  have hS : 0 < Real.sqrt (z^2+ε^2) :=
    Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
  have hb : |z| ≤ Real.sqrt (z^2+ε^2) := by
    rw [← Real.sqrt_sq_eq_abs z]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hb' : |z/Real.sqrt (z^2+ε^2)| ≤ 1 := by
    rw [abs_div,abs_of_pos hS,div_le_one₀ hS]
    exact hb
  have hb'' := abs_le.mp hb'
  exact abs_le.mpr ⟨by linarith only [hb''.1],by linarith only [hb''.2]⟩

/-- Smooth scalar positive-part approximants after a nonnegative shift,
with an error independent of the value of the shift. -/
theorem exists_smooth_tail_positive_part {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ |x|+ε/2) ∧ (∀ x, |φ x-max (x-c) 0| ≤ ε/2) ∧
      (∀ x, |deriv φ x| ≤ 1) := by
  refine ⟨smoothPart ε c,smoothPart_smooth hε c,?_,?_,smoothPart_derivative_abs hε c⟩
  · intro x
    have hh := smoothPart_bound (c := c) (x := x) hε
    have h : max (x-c) 0 ≤ |x| := by
      apply max_le (by linarith only [le_abs_self x,hc]) (abs_nonneg x)
    exact ⟨(le_max_right _ _).trans hh.1,hh.2.trans (add_le_add_left h _)⟩
  · intro x
    have hh := smoothPart_bound (c := c) (x := x) hε
    rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
    linarith only [hh.2]

end YauGap.Endpoint
