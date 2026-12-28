module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace R533.GoldenMoments

open Complex ComplexConjugate

private lemma unit_mul_conj (z : ℂ) (hz : ‖z‖ = 1) : z * conj z = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hz]
  norm_num

/-- Every unit complex number has a unit square root. -/
lemma exists_unit_sq (w : ℂ) (hw : ‖w‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z ^ 2 = w := by
  by_cases h : w = -1
  · use I
    simpa [h] using And.intro norm_I I_sq
  have hn : 1 + w ≠ 0 := by
    intro H
    apply h
    linear_combination H
  have hN : ‖1 + w‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have hwc := unit_mul_conj w hw
  have he : (1 + w) ^ 2 = w * (↑‖1 + w‖ : ℂ) ^ 2 := by
    rw [← ofReal_pow, Complex.sq_norm, ← mul_conj]
    simp only [map_add, map_one]
    linear_combination (-(1 + w)) * hwc
  refine ⟨(1 + w) / ↑‖1 + w‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hN]
  · rw [div_pow, he, mul_div_cancel_right₀]
    exact pow_ne_zero _ (ofReal_ne_zero.mpr hN)

private def phase (z : ℂ) : ℂ := if z = 0 then 1 else z / ↑‖z‖

private lemma phase_unit (z : ℂ) : ‖phase z‖ = 1 := by
  by_cases h : z = 0
  · simp [phase, h]
  · rw [phase, if_neg h, norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h)]

private lemma phase_mul (z : ℂ) : (↑‖z‖ : ℂ) * phase z = z := by
  by_cases h : z = 0
  · simp [phase, h]
  · rw [phase, if_neg h, mul_div_left_comm, div_self, mul_one]
    exact ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)

/-- Rotating the second summand can align the phases of two complex numbers. -/
lemma exists_alignment (a d : ℂ) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ‖a + d * ξ‖ = ‖a‖ + ‖d‖ := by
  refine ⟨phase a * conj (phase d), ?_, ?_⟩
  · simp [norm_mul, norm_conj, phase_unit]
  · have hD : d * (phase a * conj (phase d)) = (↑‖d‖ : ℂ) * phase a := by
      calc
        d * (phase a * conj (phase d)) =
            ((↑‖d‖ : ℂ) * phase d) * (phase a * conj (phase d)) :=
          congrArg (fun w : ℂ => w * (phase a * conj (phase d))) (phase_mul d).symm
        _ = (↑‖d‖ : ℂ) * phase a * (phase d * conj (phase d)) := by ring
        _ = _ := by rw [unit_mul_conj _ (phase_unit d), mul_one]
    rw [hD, show a + (↑‖d‖ : ℂ) * phase a = (↑‖a‖ : ℂ) * phase a +
        (↑‖d‖ : ℂ) * phase a from congrArg (fun w : ℂ => w + ↑‖d‖ * phase a) (phase_mul a).symm,
      ← add_mul, ← ofReal_add, norm_mul, phase_unit, mul_one]
    exact Complex.norm_of_nonneg (by positivity)

/-- The weighted mean of two complex points. -/
def mix (k : ℝ) (u v : ℂ) : ℂ := (k : ℂ) * u + (↑(1 - k) : ℂ) * v

private lemma normSq_on_line (m q : ℂ) (hq : ‖q‖ = 1) (r : ℝ) :
    normSq (m + (r : ℂ) * q) = normSq m + r ^ 2 + 2 * r * (m * conj q).re := by
  rw [normSq_add, normSq_mul, normSq_ofReal, normSq_eq_norm_sq q, hq]
  simp only [map_mul, conj_ofReal]
  rw [show m * ((r : ℂ) * conj q) = (r : ℂ) * (m * conj q) by ring, mul_re]
  simp
  ring

/-- Take the endpoints of the chord through `m` parallel to `q`, with weights
chosen so their mean is `m`. The displayed second moment is exact. -/
lemma exists_chord (m q : ℂ) (hm : ‖m‖ < 1) (hq : ‖q‖ = 1) :
    ∃ u v : ℂ, ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      mix k u v = m ∧ mix k (u ^ 2) (v ^ 2) = m ^ 2 + (↑(1 - normSq m) : ℂ) * q ^ 2 := by
  set l : ℝ := (m * conj q).re
  have hN : normSq m < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg m]
  set s : ℝ := Real.sqrt (l ^ 2 + 1 - normSq m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs : s ^ 2 = l ^ 2 + 1 - normSq m :=
    Real.sq_sqrt (by nlinarith [sq_nonneg l])
  set r : ℝ := -l + s
  set p : ℝ := -l - s
  have hr : 0 < r := by
    by_contra! h
    have hlsl : s ≤ l := by linarith
    have h0 : 0 ≤ l := hs0.trans hlsl
    nlinarith [mul_nonneg (sub_nonneg.mpr hlsl) (show 0 ≤ l + s by linarith)]
  have hp : p < 0 := by
    by_contra! h
    have hsL : s ≤ -l := by linarith
    have h0 : 0 ≤ -l := hs0.trans hsL
    nlinarith [mul_nonneg (sub_nonneg.mpr hsL) (show 0 ≤ -l + s by linarith)]
  have hprod : r * p = normSq m - 1 := by
    dsimp [r, p]
    nlinarith
  have hrSq : normSq m + r ^ 2 + 2 * r * l = 1 := by
    dsimp [r]
    nlinarith
  have hpSq : normSq m + p ^ 2 + 2 * p * l = 1 := by
    dsimp [p]
    nlinarith
  have hrp : 0 < r - p := by linarith
  set k : ℝ := -p / (r - p)
  have hk0 : 0 ≤ k := by
    dsimp [k]
    exact div_nonneg (by linarith) hrp.le
  have hk1 : k ≤ 1 := by
    dsimp [k]
    exact (div_le_iff₀ hrp).mpr (by linarith)
  have hc : k * r + (1 - k) * p = 0 := by
    dsimp [k]
    field_simp
    ring
  have hc2 : k * r ^ 2 + (1 - k) * p ^ 2 = 1 - normSq m := by
    linear_combination (r + p) * hc - hprod
  have hu : ‖m + (r : ℂ) * q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, normSq_on_line m q hq, hrSq]
    norm_num
  have hv : ‖m + (p : ℂ) * q‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, normSq_on_line m q hq, hpSq]
    norm_num
  have hc' : (k : ℂ) * (r : ℂ) + (↑(1 - k) : ℂ) * (p : ℂ) = 0 := by
    exact_mod_cast hc
  have hc2' : (k : ℂ) * (r : ℂ) ^ 2 + (↑(1 - k) : ℂ) * (p : ℂ) ^ 2 =
      (↑(1 - normSq m) : ℂ) := by
    exact_mod_cast hc2
  refine ⟨m + (r : ℂ) * q, m + (p : ℂ) * q, k, hk0, hk1, hu, hv, ?_, ?_⟩
  · simp only [mix, ofReal_sub, ofReal_one] at hc' ⊢
    linear_combination q * hc'
  · simp only [mix, ofReal_sub, ofReal_one] at hc' hc2' ⊢
    linear_combination 2 * m * q * hc' + q ^ 2 * hc2'

/-- The affine dependence on a unit phase of the square of a two-term norm. -/
def energy (a d w : ℂ) : ℝ := normSq a + normSq d + 2 * (a * conj (d * w)).re

lemma normSq_pair (a d w : ℂ) (hw : ‖w‖ = 1) : normSq (a + d * w) = energy a d w := by
  rw [energy, normSq_add, normSq_mul, normSq_eq_norm_sq w, hw]
  ring

lemma mix_energy (a d u v : ℂ) (k : ℝ) :
    k * energy a d u + (1 - k) * energy a d v = energy a d (mix k u v) := by
  simp [energy, mix, map_add, map_mul, conj_ofReal, add_re, add_im, mul_re, mul_im]
  ring

lemma energy_scale (a d w : ℂ) (t : ℝ) :
    energy a d ((t : ℂ) * w) =
      t * energy a d w + (1 - t) * (normSq a + normSq d) := by
  simp [energy, map_mul, conj_ofReal, mul_re, mul_im]
  ring

end R533.GoldenMoments
