module

public import R533.GoldenBound

@[expose] public section

namespace R533

open Complex ComplexConjugate

/-- The squared modulus of the constrained witness in terms of
`X = (Re z)^2`. -/
theorem p0134_balanced_normSq (U V : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    normSq (p0134 (↑(U / 2)) (↑(V / 2)) (↑(V / 2)) (-(↑(U / 2))) z) =
      4 * U ^ 2 * z.re ^ 2 * (1 - z.re ^ 2) + V ^ 2 * z.re ^ 2 := by
  have hc : z * conj z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hz]
    norm_num
  have hxy : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, normSq_apply] at h
    nlinarith
  let A : ℂ := ↑(U / 2)
  let B : ℂ := ↑(V / 2)
  have hP : p0134 A B B (-A) z * conj z ^ 2 =
      A * (conj z ^ 2 - z ^ 2) + B * (conj z + z) := by
    unfold p0134
    linear_combination
      (B * conj z + B * z * (z * conj z + 1) - A * z ^ 2 * (z * conj z + 1)) * hc
  have he := congrArg normSq hP
  have hj : normSq (conj z ^ 2) = 1 := by
    rw [normSq_eq_norm_sq, norm_pow, norm_conj, hz]
    norm_num
  rw [normSq_mul, hj, mul_one] at he
  change normSq (p0134 A B B (-A) z) = _
  rw [he]
  simp only [A, B, normSq_apply, pow_two, add_re, add_im, sub_re, sub_im,
    mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]
  linear_combination (4 * U ^ 2 * z.re ^ 2) * hxy

private theorem p0134_balanced_bound (U V M : ℝ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t ^ 2) * U ^ 2 + (1 + t) / 2 * V ^ 2 ≤ M ^ 2) :
    ∀ z : ℂ, ‖z‖ = 1 →
      ‖p0134 (↑(U / 2)) (↑(V / 2)) (↑(V / 2)) (-(↑(U / 2))) z‖ ≤ M := by
  intro z hz
  refine le_of_sq_le_sq ?_ hM
  rw [Complex.sq_norm, p0134_balanced_normSq U V z hz]
  set x : ℝ := z.re ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hx1 : x ≤ 1 := by
    have hs := Complex.sq_norm_sub_sq_re z
    rw [hz] at hs
    nlinarith [sq_nonneg z.im]
  by_cases hx : 1 / 2 ≤ x
  · have ht := h (2 * x - 1) (by linarith) (by linarith)
    nlinarith only [ht]
  · have ht := h (1 - 2 * x) (by linarith) (by linarith)
    have hdiff : 0 ≤ V ^ 2 * (1 - 2 * x) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [ht, hdiff]

private theorem balanced_coefficients (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ‖(↑(U / 2) : ℂ)‖ + ‖-(↑(U / 2) : ℂ)‖ = U ∧
      ‖(↑(V / 2) : ℂ)‖ + ‖(↑(V / 2) : ℂ)‖ = V := by
  rw [norm_neg, Complex.norm_of_nonneg (by positivity : 0 ≤ U / 2),
    Complex.norm_of_nonneg (by positivity : 0 ≤ V / 2)]
  constructor <;> ring

/-- The constrained formula expressed in terms of all candidate upper
bounds for the norm. This includes the cases `U = 0` and `V = 0`. -/
theorem p0134_constrained (U V M : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (∃ a b c d : ℂ, ‖a‖ + ‖d‖ = U ∧ ‖b‖ + ‖c‖ = V ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M) ↔
    (0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t ^ 2) * U ^ 2 + (1 + t) / 2 * V ^ 2 ≤ M ^ 2) := by
  constructor
  · rintro ⟨a, b, c, d, hAd, hBc, h⟩
    refine ⟨(norm_nonneg _).trans (h 1 (by simp)), ?_⟩
    intro t ht0 ht1
    simpa only [hAd, hBc] using p0134_moment_bound a b c d M h t ht0 ht1
  · rintro ⟨hM, h⟩
    obtain ⟨hU', hV'⟩ := balanced_coefficients U V hU hV
    exact ⟨↑(U / 2), ↑(V / 2), ↑(V / 2), -(↑(U / 2)), hU', hV',
      p0134_balanced_bound U V M hM h⟩

private lemma sqrt_five_facts : (Real.sqrt 5) ^ 2 = 5 ∧ 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hs0 := Real.sqrt_nonneg 5
  refine ⟨hs, ?_, ?_⟩
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 + Real.sqrt 5 by positivity)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 5 + 3 by positivity)]

/-- The upper estimate for the Sidon constant on `{0,1,3,4}`. -/
theorem p0134_golden_bound (a b c d : ℂ) (M : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M) :
    (‖a‖ + ‖d‖) + (‖b‖ + ‖c‖) ≤ (1 + Real.sqrt 5) / 2 * M := by
  obtain ⟨hs, hs2, hs3⟩ := sqrt_five_facts
  set s := Real.sqrt (5 : ℝ)
  let t := (3 - s) / 2
  let k := (s - 1) / 2
  let A := 1 - t ^ 2
  let B := (1 + t) / 2
  let U := ‖a‖ + ‖d‖
  let V := ‖b‖ + ‖c‖
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (h 1 (by simp))
  have hsum : 0 < A + B := by
    dsimp [A, B]
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hbalance : k ^ 2 * (A + B) = A * B := by
    dsimp [k, A, B, t]
    linear_combination ((-s ^ 2 + 6 * s - 5) / 16) * hs
  have hrecip : ((1 + s) / 2) * k = 1 := by
    dsimp [k]
    linear_combination hs / 4
  have hb : A * U ^ 2 + B * V ^ 2 ≤ M ^ 2 :=
    p0134_moment_bound a b c d M h t ht0 ht1
  have hcs : A * B * (U + V) ^ 2 ≤ (A + B) * (A * U ^ 2 + B * V ^ 2) := by
    nlinarith only [sq_nonneg (A * U - B * V)]
  have hsq : (A + B) * (k * (U + V)) ^ 2 ≤ (A + B) * M ^ 2 := by
    calc
      _ = (k ^ 2 * (A + B)) * (U + V) ^ 2 := by ring
      _ = A * B * (U + V) ^ 2 := by rw [hbalance]
      _ ≤ (A + B) * (A * U ^ 2 + B * V ^ 2) := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hsum.le
  have hnorm : k * (U + V) ≤ M :=
    le_of_sq_le_sq (le_of_mul_le_mul_left hsq hsum) hM
  calc
    U + V = ((1 + s) / 2) * (k * (U + V)) := by rw [← mul_assoc, hrecip, one_mul]
    _ ≤ ((1 + s) / 2) * M := mul_le_mul_of_nonneg_left hnorm (by linarith)

/-- The normalized real coefficients that attain the golden-ratio bound. -/
theorem p0134_golden_witness :
    ∃ a b c d : ℂ, (‖a‖ + ‖d‖) + (‖b‖ + ‖c‖) = 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ (Real.sqrt 5 - 1) / 2 := by
  obtain ⟨hs, hs2, hs3⟩ := sqrt_five_facts
  set s := Real.sqrt (5 : ℝ)
  let t := (3 - s) / 2
  let k := (s - 1) / 2
  let U := s / 5
  let V := 1 - U
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hU : 0 ≤ U := by dsimp [U]; linarith
  have hV : 0 ≤ V := by dsimp [V, U]; linarith
  have h : ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (1 - r ^ 2) * U ^ 2 + (1 + r) / 2 * V ^ 2 ≤ k ^ 2 := by
    intro r _ _
    have he : (1 - r ^ 2) * U ^ 2 + (1 + r) / 2 * V ^ 2 =
        k ^ 2 - U ^ 2 * (r - t) ^ 2 := by
      dsimp [U, V, k, t]
      linear_combination ((s ^ 2 - 6 * s - 5 + (4 * s - 10) * r) / 100) * hs
    rw [he]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨a, b, c, d, hAd, hBc, hc⟩ :=
    (p0134_constrained U V k hU hV).mpr ⟨hk, h⟩
  exact ⟨a, b, c, d, by rw [hAd, hBc]; dsimp [V]; ring, hc⟩

/-- The exact Sidon constant, expressed as the least constant in the
uniform norm inequality. -/
theorem goldenSidonConstant :
    IsLeast {C : ℝ | ∀ (a b c d : ℂ) (M : ℝ),
      (∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M) →
      (‖a‖ + ‖d‖) + (‖b‖ + ‖c‖) ≤ C * M} ((1 + Real.sqrt 5) / 2) := by
  refine ⟨p0134_golden_bound, ?_⟩
  intro C hC
  change ∀ (a b c d : ℂ) (M : ℝ),
    (∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M) →
    (‖a‖ + ‖d‖) + (‖b‖ + ‖c‖) ≤ C * M at hC
  obtain ⟨a, b, c, d, hsum, h⟩ := p0134_golden_witness
  obtain ⟨hs, hs2, _⟩ := sqrt_five_facts
  have hk : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
  have hstar := hC a b c d _ h
  rw [hsum] at hstar
  have hrecip : ((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2) = 1 := by
    linear_combination hs / 4
  have hscaled : ((1 + Real.sqrt 5) / 2) * ((Real.sqrt 5 - 1) / 2) ≤ C * ((Real.sqrt 5 - 1) / 2) := by
    rw [hrecip]
    exact hstar
  exact le_of_mul_le_mul_right hscaled hk

end R533
