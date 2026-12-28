module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
The integration step in the first-power multilinear Kakeya argument.

It is stated on an arbitrary measurable space. The preceding construction
supplies the functions `B i`; this file proves the finite-family Hölder step
which turns their mass estimates into the endpoint integral estimate.
-/

namespace R529

open scoped BigOperators ENNReal
open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Finite Hölder at equal exponents, in the form used for the Kakeya endpoint. -/
theorem lintegral_le_prod_lintegral_rpow
    {n : ℕ} (hn : 0 < n) (U : α → ℝ≥0∞) (B : Fin n → α → ℝ≥0∞)
    (hB : ∀ i, AEMeasurable (B i) μ)
    (hpoint : ∀ᵐ x ∂μ, U x ≤ ∏ i, (B i x) ^ ((1 : ℝ) / n)) :
    ∫⁻ x, U x ∂μ ≤ ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
  calc
    ∫⁻ x, U x ∂μ ≤ ∫⁻ x, ∏ i, (B i x) ^ ((1 : ℝ) / n) ∂μ :=
      lintegral_mono_ae hpoint
    _ ≤ ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
      apply ENNReal.lintegral_prod_norm_pow_le Finset.univ
      · intro i _
        exact hB i
      · simp [hn.ne']
      · intro i _
        positivity

/-- The truncated form used before monotone convergence in the paper. -/
theorem truncated_endpoint
    {n : ℕ} (hn : 0 < n) (C : ℝ≥0∞) (U : α → ℝ≥0∞)
    (B : Fin n → α → ℝ≥0∞)
    (hB : ∀ i, AEMeasurable (B i) μ)
    (hpoint : ∀ᵐ x ∂μ,
      U x ≤ C * (∏ i, (B i x) ^ ((1 : ℝ) / n))) :
    ∫⁻ x, U x ∂μ ≤ C * ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
  calc
    ∫⁻ x, U x ∂μ ≤ ∫⁻ x, C * (∏ i, (B i x) ^ ((1 : ℝ) / n)) ∂μ :=
      lintegral_mono_ae hpoint
    _ = C * ∫⁻ x, (∏ i, (B i x) ^ ((1 : ℝ) / n)) ∂μ := by
      rw [lintegral_const_mul'' C]
      exact Finset.univ.aemeasurable_fun_prod fun i _ => (hB i).pow_const _
    _ ≤ C * ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
      gcongr
      exact lintegral_le_prod_lintegral_rpow hn _ _ hB
        (Filter.Eventually.of_forall fun _ => le_rfl)

/-- A monotone family of truncated endpoint bounds has the same bound at its
pointwise supremum. This is the last `U_N ↑ U` step in the paper. -/
theorem endpoint_of_monotone_truncations
    {n : ℕ} (hn : 0 < n) (C : ℝ≥0∞) (U : α → ℝ≥0∞)
    (B : Fin n → α → ℝ≥0∞) (T : ℕ → α → ℝ≥0∞)
    (hB : ∀ i, AEMeasurable (B i) μ)
    (hT : ∀ k, AEMeasurable (T k) μ)
    (hmono : ∀ x, Monotone fun k => T k x)
    (hlim : ∀ x, ⨆ k, T k x = U x)
    (htrunc : ∀ k, ∀ᵐ x ∂μ,
      T k x ≤ C * (∏ i, (B i x) ^ ((1 : ℝ) / n))) :
    ∫⁻ x, U x ∂μ ≤ C * ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
  calc
    ∫⁻ x, U x ∂μ = ∫⁻ x, ⨆ k, T k x ∂μ := by
      apply lintegral_congr
      intro x
      exact (hlim x).symm
    _ = ⨆ k, ∫⁻ x, T k x ∂μ :=
      lintegral_iSup' hT (Filter.Eventually.of_forall hmono)
    _ ≤ C * ∏ i, (∫⁻ x, B i x ∂μ) ^ ((1 : ℝ) / n) := by
      apply iSup_le
      intro k
      exact truncated_endpoint hn C (T k) B hB (htrunc k)

/--
Normalized truncation estimate. The pointwise input is the integrated
factorization inequality (T^n \le (\int T) C^n \prod_i B_i). Taking roots
and canceling the finite positive root of the integral gives the endpoint
powers on the masses.
-/
theorem endpoint_from_normalized_truncations
    {n : ℕ} (hn : 1 < n) (C : ℝ≥0∞) (M : Fin n → ℝ≥0∞) (U : α → ℝ≥0∞)
    (T : ℕ → α → ℝ≥0∞) (B : ℕ → Fin n → α → ℝ≥0∞)
    (hB : ∀ k i, AEMeasurable (B k i) μ)
    (hT : ∀ k, AEMeasurable (T k) μ)
    (hmono : ∀ x, Monotone fun k => T k x)
    (hlim : ∀ x, ⨆ k, T k x = U x)
    (hfinite : ∀ k, (∫⁻ x, T k x ∂μ) ≠ ∞)
    (hmass : ∀ k i, (∫⁻ x, B k i x ∂μ) ≤ M i)
    (hpoint : ∀ k, ∀ᵐ x ∂μ,
      T k x ^ n ≤ (∫⁻ y, T k y ∂μ) * (C ^ n * ∏ i, B k i x)) :
    ∫⁻ x, U x ∂μ ≤
      C ^ ((n : ℝ) / (n - 1 : ℝ)) * ∏ i, (M i) ^ ((1 : ℝ) / (n - 1 : ℝ)) := by
  have hn0 : 0 < n := by omega
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by linarith
  let r := (n : ℝ)⁻¹
  let s := 1 - r
  have hr : 0 < r := inv_pos.mpr hnr
  have heq : s = ((n : ℝ) - 1) / n := by
    dsimp [s, r]
    field_simp [hnr.ne'] <;> ring
  have hs : 0 < s := heq.symm ▸ div_pos (sub_pos.mpr hn1) hnr
  have hs_inv : s⁻¹ = (n : ℝ) / (n - 1 : ℝ) := by rw [heq, inv_div]
  have hr_mul : r * s⁻¹ = (1 : ℝ) / (n - 1 : ℝ) := by
    rw [hs_inv]
    dsimp [r]
    field_simp [hnr.ne', (sub_pos.mpr hn1).ne']
  have hbound (k : ℕ) :
      ∫⁻ x, T k x ∂μ ≤
        C ^ ((n : ℝ) / (n - 1 : ℝ)) * ∏ i, (M i) ^ ((1 : ℝ) / (n - 1 : ℝ)) := by
    let I := ∫⁻ x, T k x ∂μ
    change I ≤ _
    by_cases hI : I = 0
    · simp [hI]
    have hIroot : I ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI) (hfinite k)).ne'
    have hIroot_fin : I ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr.le (hfinite k)
    have hroot : ∀ᵐ x ∂μ, T k x ≤ (I ^ r * C) * ∏ i, B k i x ^ r := by
      filter_upwards [hpoint k] with x hx
      have h := ENNReal.rpow_le_rpow hx hr.le
      change (T k x ^ n) ^ r ≤ (I * (C ^ n * ∏ i, B k i x)) ^ r at h
      rw [ENNReal.pow_rpow_inv_natCast hn0.ne',
        ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
        ENNReal.pow_rpow_inv_natCast hn0.ne', ← ENNReal.prod_rpow_of_nonneg hr.le,
        ← mul_assoc] at h
      exact h
    have hholder : I ≤ (I ^ r * C) * ∏ i, M i ^ r := by
      calc
        I ≤ (I ^ r * C) * ∏ i, (∫⁻ x, B k i x ∂μ) ^ r := by
          simpa only [one_div] using
            truncated_endpoint hn0 (I ^ r * C) (T k) (B k) (hB k)
              (by simpa only [one_div] using hroot)
        _ ≤ (I ^ r * C) * ∏ i, M i ^ r :=
          mul_le_mul' le_rfl (Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow (hmass k i) hr.le)
    have hcancel : I ^ s ≤ C * ∏ i, M i ^ r := by
      have hsplit : I ^ r * I ^ s = I := by
        rw [← ENNReal.rpow_add _ _ hI (hfinite k), show r + s = 1 by dsimp [s]; ring,
          ENNReal.rpow_one]
      apply (ENNReal.mul_le_mul_iff_left hIroot hIroot_fin).mp
      rw [mul_comm (I^s) (I^r),mul_comm (C*∏i,M i^r) (I^r)]
      calc
        I ^ r * I ^ s = I := hsplit
        _ ≤ (I ^ r * C) * ∏ i, M i ^ r := hholder
        _ = I ^ r * (C * ∏ i, M i ^ r) := mul_assoc _ _ _
    have hsinv : 0 ≤ s⁻¹ := (inv_pos.mpr hs).le
    have h := ENNReal.rpow_le_rpow hcancel hsinv
    rw [ENNReal.rpow_rpow_inv hs.ne', ENNReal.mul_rpow_of_nonneg _ _ hsinv,
      ← ENNReal.prod_rpow_of_nonneg hsinv] at h
    simp_rw [← ENNReal.rpow_mul, hr_mul] at h
    simpa only [hs_inv] using h
  calc
    ∫⁻ x, U x ∂μ = ∫⁻ x, ⨆ k, T k x ∂μ :=
      lintegral_congr fun x => (hlim x).symm
    _ = ⨆ k, ∫⁻ x, T k x ∂μ :=
      lintegral_iSup' hT (Filter.Eventually.of_forall hmono)
    _ ≤ C ^ ((n : ℝ) / (n - 1 : ℝ)) * ∏ i, (M i) ^ ((1 : ℝ) / (n - 1 : ℝ)) :=
      iSup_le hbound

end R529
