module

public import Gap.Angular.MaskEnergyIntegrals

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace ENNReal

@[expose] public section

namespace YauGap

theorem abs_mul_log_abs_le (a : ℝ) : |a| * |Real.log (|a|)| ≤ 1+a^2 := by
  by_cases h0 : a = 0
  · simp [h0]
  let b := |a|
  have hb : 0 < b := abs_pos.mpr h0
  have hb2 : b^2 = a^2 := sq_abs _
  change b*|Real.log b| ≤ 1+a^2
  by_cases h : 1 ≤ b
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hb) hb.le
    nlinarith only [hh,hb2,hb]
  · have h' := le_of_not_ge h
    rw [abs_of_nonpos (Real.log_nonpos hb.le h')]
    have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hL
    have hh := mul_le_mul_of_nonneg_left hL hb.le
    rw [mul_sub,mul_inv_cancel₀ hb.ne',mul_one] at hh
    nlinarith only [hh,hb2,hb,sq_nonneg a]

theorem maskMean_pointwise_sq (χ : ℝ → ℝ) {L : NNReal} (hL : LipschitzWith L χ)
    (hsupp : ∀ u, 2 < |u| → χ u = 0) {j : ℕ} (hj : 0 < j) (S : Finset ℤ) (a : ℝ) :
    (∑ l ∈ S, (amplitudeMask χ j l a - a * cutoffMultiplier χ j l 1)^2) ≤
      (10*(L : ℝ)^2/(j*(Real.log 2)^2)) * (1+a^2)^2 := by
  have q := sum_cutoff_diff_sq_le hL hsupp hj S (Real.logb 2 |a|) (Real.logb 2 |(1 : ℝ)|)
  have he (l : ℤ) : (amplitudeMask χ j l a - a*cutoffMultiplier χ j l 1)^2 =
      a^2 * (cutoffMultiplier χ j l a - cutoffMultiplier χ j l 1)^2 := by
    rw [amplitudeMask_eq_mul]
    ring
  simp only [he,← Finset.mul_sum]
  calc
    _ ≤ a^2*((10*(L : ℝ)^2/j)*(Real.logb 2 |a|-Real.logb 2 |(1 : ℝ)|)^2) :=
      mul_le_mul_of_nonneg_left q (sq_nonneg _)
    _ = (10*(L : ℝ)^2/(j*(Real.log 2)^2)) * (|a| * |Real.log (|a|)|)^2 := by
      rw [Real.logb,Real.logb, abs_one,Real.log_one,zero_div,sub_zero,mul_pow,div_pow,sq_abs,sq_abs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (abs_mul_log_abs_le a) 2) (by positivity)

namespace Geometry

open Selection Moving Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smooth_maskMeans_sum_sq_le (h : SmoothPair ρ A) {χ : ℝ → ℝ} {L : NNReal}
    (hχ : ContDiff ℝ ∞ χ) (hL : LipschitzWith L χ) (hsupp : ∀ u, 2 < |u| → χ u = 0)
    {j : ℕ} (hj : 0 < j) (S : Finset ℤ) {a : Amb n → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : (∫ x, a x ∂weighted ρ) = 0) :
    let τ := weighted ρ
    (∑ l ∈ S, (∫ x, amplitudeMask χ j l (a x) ∂τ)^2) ≤
      (10*(L : ℝ)^2/(j*(Real.log 2)^2)) * (1+massSq τ a)^2 := by
  dsimp only
  let τ := weighted ρ
  have := h.2.2.1.1
  let B x := 1+(a x)^2
  let C := 10*(L : ℝ)^2/(j*(Real.log 2)^2)
  let z l x := amplitudeMask χ j l (a x)
  let e l x := z l x - a x * cutoffMultiplier χ j l 1
  let f l x := e l x / Real.sqrt (B x)
  let g x := Real.sqrt (B x)
  have hB (x : Amb n) : 0 < B x := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hG : Continuous g := (continuous_const.add (ha.continuous.pow 2)).sqrt
  have hE (l : ℤ) : Continuous (e l) :=
    ((amplitudeMask_smooth hχ hsupp hj l).continuous.comp ha.continuous).sub (ha.continuous.mul_const _)
  have hF (l : ℤ) : Continuous (f l) := (hE l).div hG (fun x ↦ (Real.sqrt_pos.mpr (hB x)).ne')
  have hg : MemLp g 2 τ := memLp_roundSupport h.2.2.1.2.1 hG
  have hf (l : ℤ) : MemLp (f l) 2 τ := memLp_roundSupport h.2.2.1.2.1 (hF l)
  have hBB : (∫ x, g x^2 ∂τ) = 1+massSq τ a := by
    have hh (x : Amb n) : g x^2 = B x := Real.sq_sqrt (hB x).le
    simp only [hh,B]
    have hi : Integrable (fun x ↦ a x^2) τ := h.2.2.1.integrable (ha.continuous.pow 2)
    rw [integral_add (integrable_const (1:ℝ)) hi,integral_const]
    simp [massSq]
  have hM (l : ℤ) : (∫ x, f l x*g x ∂τ) = ∫ x, z l x ∂τ := by
    have he : (fun x ↦ f l x*g x) = e l := funext (fun x ↦
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hB x)).ne')
    rw [he]
    unfold e
    have hZ : Integrable (z l) τ := h.2.2.1.integrable
      ((amplitudeMask_smooth hχ hsupp hj l).continuous.comp ha.continuous)
    have hAW : Integrable (fun x ↦ a x * cutoffMultiplier χ j l 1) τ :=
      (h.2.2.1.integrable ha.continuous).mul_const _
    rw [integral_sub hZ hAW,integral_mul_const,ha₀,zero_mul,sub_zero]
  have hEach (l : ℤ) : (∫ x,z l x ∂τ)^2 ≤ (1+massSq τ a)*(∫ x, (f l x)^2 ∂τ) := by
    have hh := integral_abs_mul_le_sqrt_mul_sqrt (hf l) hg
    have hI := (norm_integral_le_integral_norm (μ := τ) (fun x ↦ f l x*g x)).trans (by
      simpa only [Real.norm_eq_abs,abs_mul] using hh)
    rw [hM,hBB] at hI
    have hS := pow_le_pow_left₀ (norm_nonneg _) hI 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (by rw [← hBB]; exact integral_nonneg (fun _ ↦ sq_nonneg _)),mul_comm] at hS
    exact hS
  have hSum : (∑ l ∈ S, ∫ x,(f l x)^2 ∂τ) ≤ C*(1+massSq τ a) := by
    have hi (l : ℤ) : Integrable (fun x ↦ (f l x)^2) τ := h.2.2.1.integrable ((hF l).pow 2)
    have hC : Integrable (fun x ↦ C*B x) τ :=
      h.2.2.1.integrable ((continuous_const.add (ha.continuous.pow 2)).const_mul C)
    calc
      _ = ∫ x, ∑ l ∈ S,(f l x)^2 ∂τ := (integral_finsetSum _ (fun l _ ↦ hi l)).symm
      _ ≤ ∫ x, C*B x ∂τ := by
        apply integral_mono (integrable_finsetSum S (fun l _ ↦ hi l)) hC
        intro x
        have hB' := Real.sq_sqrt (hB x).le
        have hPoint (l : ℤ) : (f l x)^2 = (e l x)^2 / B x := by
          change (_/Real.sqrt (B x))^2 = _
          rw [div_pow,hB']
        simp only [hPoint,← Finset.sum_div,div_le_iff₀ (hB x)]
        have hh := maskMean_pointwise_sq χ hL hsupp hj S (a x)
        convert hh using 1
        unfold B C
        ring
      _ = _ := by
        rw [integral_const_mul,← hBB]
        apply congrArg (C*·)
        apply integral_congr_ae
        exact ae_of_all _ (fun x ↦ (Real.sq_sqrt (hB x).le).symm)
  change (∑ l ∈ S, (∫ x,z l x ∂τ)^2) ≤ C*(1+massSq τ a)^2
  calc
    _ ≤ ∑ l ∈ S,(1+massSq τ a)*(∫ x,(f l x)^2 ∂τ) := Finset.sum_le_sum (fun l _ ↦ hEach l)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hB0 : 0 ≤ 1+massSq τ a := by
        rw [← hBB]
        exact integral_nonneg (fun _ ↦ sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left hSum hB0).trans_eq (by ring)

end Geometry

end YauGap
