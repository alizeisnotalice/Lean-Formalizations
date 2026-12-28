module

public import R533.PhaseSOS

@[expose] public section

/-! Real and complex unconditional constants in the uniform norm. -/
noncomputable section
namespace R533.Phase
open ComplexConjugate

def realSign (s : ℂ) : Prop := s = 1 ∨ s = -1
def complexSign (s : ℂ) : Prop := ‖s‖ = 1

/-- The coefficients of the input are complex for both sign classes. -/
def operatorBound (k : ℕ) (S : ℂ → Prop) (C : ℝ) : Prop :=
  ∀ (a b c d : ℂ) (M : ℝ), (∀ z : ℂ, ‖z‖ = 1 → ‖eval k a b c d z‖ ≤ M) →
    ∀ u v w y, S u → S v → S w → S y →
      ∀ z : ℂ, ‖z‖ = 1 → ‖eval k (u*a) (v*b) (w*c) (y*d) z‖ ≤ C * M

private theorem align (a : ℂ) : ∃ u : ℂ, complexSign u ∧ u * a = ↑‖a‖ := by
  by_cases ha : a = 0
  · exact ⟨1, by simp [complexSign], by simp [ha]⟩
  refine ⟨↑‖a‖ / a, ?_, div_mul_cancel₀ _ ha⟩
  simp [complexSign, norm_div, ha]

/-- The scalar Sidon inequality is equivalent to the uniform complex-sign bound. -/
theorem complexBound_iff (k : ℕ) (C : ℝ) :
    operatorBound k complexSign C ↔
      ∀ (a b c d : ℂ) (M : ℝ), (∀ z : ℂ, ‖z‖ = 1 → ‖eval k a b c d z‖ ≤ M) →
        ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ ≤ C * M := by
  constructor
  · intro h a b c d M hM
    obtain ⟨u, hu, eu⟩ := align a
    obtain ⟨v, hv, ev⟩ := align b
    obtain ⟨w, hw, ew⟩ := align c
    obtain ⟨y, hy, ey⟩ := align d
    have H := h a b c d M hM u v w y hu hv hw hy 1 norm_one
    simp only [eval, one_pow, mul_one, eu, ev, ew, ey, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs] at H
    exact (le_abs_self _).trans H
  · intro h a b c d M hM u v w y hu hv hw hy z hz
    unfold complexSign at hu hv hw hy
    refine le_trans ?_ (h a b c d M hM)
    unfold eval
    calc
      _ ≤ (‖u * a‖ + ‖v * b * z ^ k‖) + ‖w * c * z ^ 3‖ + ‖y * d * z ^ 6‖ := by
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ = _ := by simp [norm_mul, norm_pow, hz, hu, hv, hw, hy]

/-- The input uses only the progression 0,3,6. -/
theorem progression (k : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖eval k 1 0 2 (-1) z‖ ≤ 2 * Real.sqrt 2 := by
  let w := z ^ 3
  have hw : ‖w‖ = 1 := by simp [w, norm_pow, hz]
  have hww : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
    norm_num
  have hpoly : eval k 1 0 2 (-1) z = w * (2 + conj w - w) := by
    unfold eval
    rw [show z ^ 6 = w ^ 2 by simp [w, ← pow_mul]]
    change 1 + 0 * z ^ k + 2 * w + -1 * w ^ 2 = _
    linear_combination -hww
  rw [hpoly, norm_mul, hw, one_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Complex.sq_norm, Complex.normSq_apply]
  have hi := Complex.sq_norm_sub_sq_re w
  rw [hw] at hi
  norm_num
  nlinarith [sq_nonneg w.re]

theorem real_lower (k : ℕ) (C : ℝ) (h : operatorBound k realSign C) :
    Real.sqrt 2 ≤ C := by
  have h1 : realSign 1 := Or.inl rfl
  have hn : realSign (-1) := Or.inr rfl
  have H := h 1 0 2 (-1) _ (progression k) 1 1 1 (-1) h1 h1 h1 hn 1 norm_one
  have hval : eval k (1*1) (1*0) (1*2) (-1 * -1) 1 = (4 : ℂ) := by norm_num [eval]
  rw [hval] at H
  norm_num at H
  apply le_of_mul_le_mul_right _ (show 0 < 2 * Real.sqrt 2 by positivity)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem complex_lower (k : ℕ) (hk : k = 1 ∨ k = 2) (C : ℝ)
    (h : operatorBound k complexSign C) : Real.sqrt 2 < C := by
  have hsid := (complexBound_iff k C).mp h
  rcases hk with rfl | rfl
  · obtain ⟨a,b,c,d,M,hM,hP,hgap⟩ := witness0136
    have hc := lt_of_mul_lt_mul_right (hgap.trans_le (hsid a b c d M hP)) hM.le
    exact lt_trans (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) hc
  · obtain ⟨a,b,c,d,M,hM,hP,hgap⟩ := witness0236
    have hc := lt_of_mul_lt_mul_right (hgap.trans_le (hsid a b c d M hP)) hM.le
    exact lt_trans (by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) hc

end R533.Phase

