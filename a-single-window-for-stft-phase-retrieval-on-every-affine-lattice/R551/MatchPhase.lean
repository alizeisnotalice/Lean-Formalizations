module

public import R551.Window
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Comparison of the phase gradient with its square-root homogeneous model. -/

namespace R551

noncomputable section

/-- The phase gradient appearing in the frequency limit in Section 2. -/
def phaseGradient {d : ℕ} (x : Space d) : Space d :=
  (3 / 2 : ℝ) • ((Real.sqrt (radius x))⁻¹ • x)

/-- The square-root homogeneous approximation to `(2/3) • phaseGradient`. -/
def homogeneousChirp {d : ℕ} (x : Space d) : Space d :=
  (Real.sqrt ‖x‖)⁻¹ • x

/-- The explicit inverse of the square-root homogeneous chirp. -/
def homogeneousChirpInv {d : ℕ} (u : Space d) : Space d := ‖u‖ • u

theorem norm_homogeneousChirp {d : ℕ} (x : Space d) :
    ‖homogeneousChirp x‖ = Real.sqrt ‖x‖ := by
  rw [homogeneousChirp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hx : 0 < ‖x‖
  · have hs := Real.sqrt_pos.2 hx
    calc (Real.sqrt ‖x‖)⁻¹ * ‖x‖ = (Real.sqrt ‖x‖)⁻¹ * (Real.sqrt ‖x‖ * Real.sqrt ‖x‖) :=
      congrArg (fun y : ℝ => (Real.sqrt ‖x‖)⁻¹ * y) (Real.mul_self_sqrt (norm_nonneg x)).symm
      _ = _ := by rw [←mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  · have hzero : ‖x‖ = 0 := le_antisymm (le_of_not_gt hx) (norm_nonneg _)
    simp [hzero]

theorem sqrt_norm_homogeneousChirpInv {d : ℕ} (u : Space d) :
    Real.sqrt ‖homogeneousChirpInv u‖ = ‖u‖ := by
  rw [homogeneousChirpInv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_mul_self (norm_nonneg _)]

theorem homogeneousChirp_leftInverse {d : ℕ} (x : Space d) :
    homogeneousChirpInv (homogeneousChirp x) = x := by
  rw [homogeneousChirpInv, norm_homogeneousChirp, homogeneousChirp, smul_smul]
  by_cases hx : x = 0
  · simp [hx]
  · rw [mul_inv_cancel₀ (Real.sqrt_pos.2 (norm_pos_iff.mpr hx)).ne', one_smul]

theorem homogeneousChirp_rightInverse {d : ℕ} (u : Space d) :
    homogeneousChirp (homogeneousChirpInv u) = u := by
  rw [homogeneousChirp, sqrt_norm_homogeneousChirpInv, homogeneousChirpInv, smul_smul]
  by_cases hu : u = 0
  · simp [hu]
  · rw [inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne', one_smul]

theorem homogeneousChirpInv_bound {d : ℕ} (u v : Space d) :
    ‖homogeneousChirpInv u - homogeneousChirpInv v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hid : ‖u‖ • u - ‖v‖ • v = ‖u‖ • (u - v) + (‖u‖ - ‖v‖) • v := by
    rw [smul_sub, sub_smul]
    abel
  rw [homogeneousChirpInv, homogeneousChirpInv, hid]
  calc
    ‖‖u‖ • (u - v) + (‖u‖ - ‖v‖) • v‖ ≤ ‖‖u‖ • (u - v)‖ + ‖(‖u‖ - ‖v‖) • v‖ :=
      norm_add_le _ _
    _ ≤ ‖u‖ * ‖u - v‖ + ‖u - v‖ * ‖v‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u)]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v) (norm_nonneg v)) _
    _ = _ := by ring

private theorem radius_norm_upper {d : ℕ} (x : Space d) : radius x ≤ ‖x‖ + 1 := by
  apply Real.sqrt_le_iff.2
  exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩

theorem norm_le_radius {d : ℕ} (x : Space d) : ‖x‖ ≤ radius x :=
  Real.le_sqrt_of_sq_le (by linarith)

private theorem radius_norm_diff {d : ℕ} (x y : Space d) :
    |radius x - ‖y‖| ≤ ‖x - y‖ + 1 := by
  rw [show radius x - ‖y‖ = (‖x‖ - ‖y‖) + (radius x - ‖x‖) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (sub_nonneg.mpr (norm_le_radius x))]
  exact add_le_add (abs_norm_sub_norm_le x y) (by linarith [radius_norm_upper x])

private theorem inv_sqrt_diff_weighted (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s * |(Real.sqrt s)⁻¹ - (Real.sqrt t)⁻¹| ≤ |s - t| / Real.sqrt t := by
  let a := Real.sqrt s
  let b := Real.sqrt t
  have ha : 0 < a := Real.sqrt_pos.2 hs
  have hb : 0 < b := Real.sqrt_pos.2 ht
  have hsa : s = a ^ 2 := (Real.sq_sqrt hs.le).symm
  have htb : t = b ^ 2 := (Real.sq_sqrt ht.le).symm
  change s * |a⁻¹ - b⁻¹| ≤ |s - t| / b
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp, abs_div,
    abs_of_nonneg (mul_nonneg ha.le hb.le)]
  rw [hsa, htb, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
    abs_mul, abs_of_nonneg (add_nonneg ha.le hb.le), abs_sub_comm a b]
  have hid : a ^ 2 * (|b - a| / (a * b)) = |b - a| * a / b := by field_simp
  rw [hid]
  exact (div_le_div_iff_of_pos_right hb).2
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb.le) (abs_nonneg _))

/-- Direct comparison, including the bounded error from smoothing the norm
near the origin. No differentiability of an inverse map is required. -/
theorem phaseGradient_comparison {d : ℕ} (x y : Space d) (hy : 0 < ‖y‖) :
    ‖phaseGradient x - (3 / 2 : ℝ) • homogeneousChirp y‖ ≤
      (3 / 2 : ℝ) * ((2 * ‖x - y‖ + 1) / Real.sqrt ‖y‖) := by
  let a : ℝ := (Real.sqrt (radius x))⁻¹
  let b : ℝ := (Real.sqrt ‖y‖)⁻¹
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hsplit : a • x - b • y = (a - b) • x + b • (x - y) := by
    rw [sub_smul, smul_sub]
    abel
  have hbound : ‖a • x - b • y‖ ≤ (2 * ‖x - y‖ + 1) / Real.sqrt ‖y‖ := by
    rw [hsplit]
    calc
      ‖(a - b) • x + b • (x - y)‖ ≤ ‖(a - b) • x‖ + ‖b • (x - y)‖ :=
        norm_add_le _ _
      _ ≤ radius x * |a - b| + b * ‖x - y‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        rw [mul_comm |a - b| ‖x‖]
        exact add_le_add_left (mul_le_mul_of_nonneg_right (norm_le_radius x) (abs_nonneg _)) _
      _ ≤ |radius x - ‖y‖| / Real.sqrt ‖y‖ + b * ‖x - y‖ :=
        add_le_add_left (inv_sqrt_diff_weighted (radius x) ‖y‖ (radius_pos x) hy) _
      _ ≤ (‖x - y‖ + 1) / Real.sqrt ‖y‖ + b * ‖x - y‖ :=
        add_le_add_left ((div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hy)).2
          (radius_norm_diff x y)) _
      _ = _ := by dsimp [b]; ring
  change ‖(3 / 2 : ℝ) • (a • x) - (3 / 2 : ℝ) • (b • y)‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact mul_le_mul_of_nonneg_left hbound (by norm_num)

end
end R551
