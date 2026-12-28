module

public import R533.GoldenMoments
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace R533

open Complex ComplexConjugate GoldenMoments

/-- The polynomial on the frequencies `0,1,3,4`. -/
def p0134 (a b c d z : ℂ) : ℂ := a + b * z + c * z ^ 3 + d * z ^ 4

private lemma averaged_p0134 (a b c d : ℂ) (M : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M)
    (w : ℂ) (hw : ‖w‖ = 1) :
    normSq (a + d * w ^ 2) + normSq (b + c * w) ≤ M ^ 2 := by
  obtain ⟨z, hz, hzsq⟩ := exists_unit_sq w hw
  have hneg : ‖-z‖ = 1 := by simpa only [norm_neg] using hz
  have hpos' := pow_le_pow_left₀ (norm_nonneg _) (h z hz) 2
  have hneg' := pow_le_pow_left₀ (norm_nonneg _) (h (-z) hneg) 2
  rw [Complex.sq_norm] at hpos' hneg'
  have hpos : p0134 a b c d z = (a + d * w ^ 2) + z * (b + c * w) := by
    rw [← hzsq, p0134]
    ring
  have hneg : p0134 a b c d (-z) = (a + d * w ^ 2) - z * (b + c * w) := by
    rw [← hzsq, p0134]
    ring
  rw [hpos, normSq_add, normSq_mul z, normSq_eq_norm_sq z, hz, one_pow, one_mul] at hpos'
  rw [hneg, normSq_sub, normSq_mul z, normSq_eq_norm_sq z, hz, one_pow, one_mul] at hneg'
  linarith

private lemma even_moment (a d η ξ u v : ℂ) (k t : ℝ) (hη : ‖η‖ = 1)
    (hξ : ‖ξ‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : mix k (u ^ 2) (v ^ 2) = mix (t ^ 2) (η ^ 2) ξ) :
    k * normSq (a + d * u ^ 2) + (1 - k) * normSq (a + d * v ^ 2) =
      t ^ 2 * normSq (a + d * η ^ 2) + (1 - t ^ 2) * normSq (a + d * ξ) := by
  have hu' : ‖u ^ 2‖ = 1 := by simp [norm_pow, hu]
  have hv' : ‖v ^ 2‖ = 1 := by simp [norm_pow, hv]
  have hη' : ‖η ^ 2‖ = 1 := by simp [norm_pow, hη]
  rw [normSq_pair a d _ hu', normSq_pair a d _ hv', normSq_pair a d _ hη',
    normSq_pair a d _ hξ, mix_energy, mix_energy, h]

private lemma odd_moment (b c η u v : ℂ) (k t : ℝ) (hη : ‖η‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : mix k u v = (t : ℂ) * η) :
    k * normSq (b + c * u) + (1 - k) * normSq (b + c * v) =
      t * normSq (b + c * η) + (1 - t) * (normSq b + normSq c) := by
  rw [normSq_pair b c u hu, normSq_pair b c v hv, normSq_pair b c η hη,
    mix_energy, h, energy_scale]

/-- The right side of the constrained estimate, for every moment parameter
in the closed unit interval and arbitrary complex coefficients. -/
theorem p0134_moment_bound (a b c d : ℂ) (M : ℝ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖p0134 a b c d z‖ ≤ M)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) * (‖a‖ + ‖d‖) ^ 2 + (1 + t) / 2 * (‖b‖ + ‖c‖) ^ 2 ≤ M ^ 2 := by
  obtain ⟨η, hη, hbc⟩ := exists_alignment b c
  obtain ⟨ξ, hξ, had⟩ := exists_alignment a d
  rcases eq_or_lt_of_le ht1 with rfl | ht
  · have he := averaged_p0134 a b c d M h η hη
    rw [normSq_eq_norm_sq (b + c * η), hbc] at he
    nlinarith [normSq_nonneg (a + d * η ^ 2)]
  obtain ⟨q, hq, hq2⟩ := exists_unit_sq ξ hξ
  let m : ℂ := (t : ℂ) * η
  have hm : ‖m‖ = t := by
    dsimp [m]
    rw [norm_mul, Complex.norm_of_nonneg ht0, hη, mul_one]
  obtain ⟨u, v, k, hk0, hk1, hu, hv, h₁, h₂⟩ :=
    exists_chord m q (hm.trans_lt ht) hq
  have h₂' : mix k (u ^ 2) (v ^ 2) = mix (t ^ 2) (η ^ 2) ξ := by
    rw [h₂, normSq_eq_norm_sq m, hm, hq2, mix]
    dsimp [m]
    rw [mul_pow, ofReal_pow]
  have heev := even_moment a d η ξ u v k t hη hξ hu hv h₂'
  have hodd := odd_moment b c η u v k t hη hu hv h₁
  rw [normSq_eq_norm_sq (a + d * ξ), had] at heev
  rw [normSq_eq_norm_sq (b + c * η), hbc, normSq_eq_norm_sq b, normSq_eq_norm_sq c] at hodd
  have htotal := add_le_add
    (mul_le_mul_of_nonneg_left (averaged_p0134 a b c d M h u hu) hk0)
    (mul_le_mul_of_nonneg_left (averaged_p0134 a b c d M h v hv) (sub_nonneg.mpr hk1))
  have hev_nonneg : 0 ≤ t ^ 2 * normSq (a + d * η ^ 2) :=
    mul_nonneg (sq_nonneg _) (normSq_nonneg _)
  have hodd_nonneg : 0 ≤ (1 - t) * (‖b‖ - ‖c‖) ^ 2 :=
    mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg _)
  linarith only [htotal, heev, hodd, hev_nonneg, hodd_nonneg]

end R533
