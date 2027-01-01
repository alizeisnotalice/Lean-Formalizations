module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace YauGap.Selection

/-- The squared scalar cap `ψ_L` in the volume-potential estimate. -/
noncomputable def squareCap (L x : ℝ) : ℝ := min (x^2) (L^2)

/-- The average of the squared cap along the segment from zero. -/
noncomputable def averageSquareCap (L x : ℝ) : ℝ :=
  ∫ t : ℝ in 0..1, squareCap L (t*x)

theorem averageSquareCap_eq {L x : ℝ} (h : |x| ≤ L) :
    averageSquareCap L x = x^2/3 := by
  have hL : 0 ≤ L := (abs_nonneg x).trans h
  unfold averageSquareCap
  calc
    _ = ∫ t : ℝ in 0..1, t^2*x^2 := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have htx : |t*x| ≤ L := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h
      change squareCap L (t*x) = t^2*x^2
      have hSq : (t*x)^2 ≤ L^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htx 2
      rw [show squareCap L (t*x) = (t*x)^2 from min_eq_left hSq, mul_pow]
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      norm_num
      ring

theorem averageSquareCap_le (L x : ℝ) : averageSquareCap L x ≤ L^2 := by
  have hc : Continuous (fun t : ℝ => squareCap L (t*x)) := by
    unfold squareCap
    fun_prop
  calc
    _ ≤ ∫ _ : ℝ in 0..1, L^2 := intervalIntegral.integral_mono_on zero_le_one
      (hc.intervalIntegrable 0 1) intervalIntegrable_const (fun _ _ => min_le_right _ _)
    _ = _ := by simp

/-- Pointwise inequality in Proposition 4.2, with a genuine dyadic-amplitude
tail rather than a uniform fourth-moment assumption. -/
theorem squareCap_one_le_amplitude_tail {L x : ℝ} (hL : 1 ≤ L) :
    squareCap 1 x ≤ 3 * (squareCap L x - 2 * averageSquareCap L x) +
      if L < |x| then 4*L^2 else 0 := by
  by_cases h : |x| ≤ L
  · have hSq : x^2 ≤ L^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [ite_eq_right (not_lt_of_ge h), averageSquareCap_eq h,
      show squareCap L x = x^2 from min_eq_left hSq, add_zero]
    have hCap : squareCap 1 x ≤ x^2 := min_le_left _ _
    linarith only [hCap]
  · have hSq : L^2 ≤ x^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by linarith : 0 ≤ L) (le_of_not_ge h) 2
    rw [ite_eq_left (lt_of_not_ge h), show squareCap L x = L^2 from min_eq_right hSq]
    have hCap : squareCap 1 x ≤ (1 : ℝ)^2 := min_le_right _ _
    have hOne : (1 : ℝ)^2 ≤ L^2 := pow_le_pow_left₀ zero_le_one hL 2
    linarith only [hCap, hOne, averageSquareCap_le L x]

/-- Projection of a scalar to the closed unit interval centered at zero. -/
noncomputable def clampUnit (x : ℝ) : ℝ := min 1 (max (-1) x)

/-- Primitive of `min(1, |x|)` written as a signed square on the central
interval and continued linearly outside. -/
noncomputable def potentialPrimitive (x : ℝ) : ℝ :=
  (1/2)*clampUnit x * |clampUnit x| + (x-clampUnit x)

private theorem clampUnit_mono : Monotone clampUnit :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

private theorem clampUnit_lipschitz : LipschitzWith 1 clampUnit :=
  (LipschitzWith.id.const_max (-1 : ℝ)).const_min 1

private theorem signed_square_diff {x y : ℝ} (h : x ≤ y) :
    (y-x)^2 ≤ 2*(y*|y|-x*|x|) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]
    have hmul := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hx.trans h) hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hx]
  · by_cases hy : 0 ≤ y
    · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy]
      nlinarith [sq_nonneg (x+y)]
    · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr (le_of_not_ge hy))]

private theorem potentialPrimitive_sq_diff_of_le {x y : ℝ} (h : x ≤ y) :
    (y-x)^2 ≤ 8*(potentialPrimitive y - potentialPrimitive x) +
      2*(potentialPrimitive y - potentialPrimitive x)^2 := by
  let u := clampUnit x
  let v := clampUnit y
  let d := potentialPrimitive y - potentialPrimitive x
  let c := v-u
  let e := (y-v)-(x-u)
  have huv : u ≤ v := clampUnit_mono h
  have hclip : v-u ≤ y-x := by
    have hh := clampUnit_lipschitz.dist_le_mul y x
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv),
      abs_of_nonneg (sub_nonneg.mpr h), u, v] using hh
  have he : 0 ≤ e := by dsimp [e]; linarith only [hclip]
  have hdEq : d = (1/2)*(v*|v|-u*|u|) + e := by
    dsimp only [d, e, u, v, potentialPrimitive]
    ring
  have hcentral := signed_square_diff huv
  have hc : c^2 ≤ 4*d := by dsimp only [c]; linarith only [hdEq, hcentral, he]
  have he' : e ≤ d := by linarith only [hdEq, hcentral, sq_nonneg (v-u)]
  have hesq : e^2 ≤ d^2 := pow_le_pow_left₀ he he' 2
  have hadd : y-x = c+e := by dsimp [c, e]; ring
  rw [hadd]
  nlinarith only [hc, hesq, sq_nonneg (c-e)]

/-- The global inverse modulus used in Proposition 4.2, in squared form.
In particular it holds while the arguments cross either clipping threshold. -/
theorem potentialPrimitive_sq_diff_le (x y : ℝ) :
    (x-y)^2 ≤ 8*|potentialPrimitive x-potentialPrimitive y| +
      2*(potentialPrimitive x-potentialPrimitive y)^2 := by
  rcases le_total y x with h | h
  · exact (potentialPrimitive_sq_diff_of_le h).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) le_rfl)
  · have h₁ := potentialPrimitive_sq_diff_of_le h
    rw [show (y-x)^2 = (x-y)^2 by ring,
      show (potentialPrimitive y - potentialPrimitive x)^2 =
        (potentialPrimitive x - potentialPrimitive y)^2 by ring] at h₁
    exact h₁.trans
      (add_le_add (mul_le_mul_of_nonneg_left
        ((le_abs_self (potentialPrimitive y - potentialPrimitive x)).trans_eq (abs_sub_comm _ _))
        (by norm_num)) le_rfl)

/-- The primitive vanishes at zero. -/
theorem potentialPrimitive_zero : potentialPrimitive 0 = 0 := by
  norm_num [potentialPrimitive, clampUnit]

/-- A volume mean of the primitive has a genuine scalar preimage. -/
theorem potentialPrimitive_surjective : Function.Surjective potentialPrimitive := by
  intro z
  by_cases hz : 0 ≤ z
  · by_cases hz₁ : z ≤ 1/2
    · let x := Real.sqrt (2*z)
      have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
      have hxSq : x^2 = 2*z := Real.sq_sqrt (by positivity)
      have hx₁ : x ≤ 1 := by nlinarith only [hxSq, hz₁, sq_nonneg (x-1)]
      have hclip : clampUnit x = x := by
        rw [clampUnit, max_eq_right (by linarith only [hx₀]), min_eq_right hx₁]
      refine ⟨x, ?_⟩
      rw [potentialPrimitive, hclip, abs_of_nonneg hx₀, sub_self, add_zero, mul_assoc, ← pow_two, hxSq]
      ring
    · let x := z+1/2
      have hx₁ : 1 ≤ x := by dsimp [x]; linarith only [le_of_not_ge hz₁]
      refine ⟨x, ?_⟩
      have hclip : clampUnit x = 1 := by
        rw [clampUnit, max_eq_right (by linarith only [hx₁]), min_eq_left hx₁]
      rw [potentialPrimitive, hclip, abs_one]
      dsimp [x]
      ring
  · by_cases hz₁ : -(1/2) ≤ z
    · let x := -(Real.sqrt (-2*z))
      have hx₀ : x ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
      have hxSq : x^2 = -2*z := by
        dsimp [x]
        rw [neg_sq, Real.sq_sqrt (by linarith only [le_of_not_ge hz])]
      have hx₁ : -1 ≤ x := by nlinarith only [hxSq, hz₁, sq_nonneg (x+1)]
      have hclip : clampUnit x = x := by
        rw [clampUnit, max_eq_right hx₁, min_eq_right (by linarith only [hx₀])]
      refine ⟨x, ?_⟩
      rw [potentialPrimitive, hclip, abs_of_nonpos hx₀, sub_self, add_zero]
      nlinarith only [hxSq]
    · let x := z-1/2
      have hx₁ : x ≤ -1 := by dsimp [x]; linarith only [le_of_not_ge hz₁]
      refine ⟨x, ?_⟩
      have hclip : clampUnit x = -1 := by
        rw [clampUnit, max_eq_left hx₁, min_eq_right (by norm_num)]
      rw [potentialPrimitive, hclip]
      dsimp [x]
      norm_num
      ring

/-- The normalized amplitude law forces a nontrivial amount of the
capped potential whenever the corresponding scale is bounded below. -/
theorem scalar_scale_le_capped_amplitude {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    min 1 (s/4) * (a^2-1/4) ≤ a^2 * min 1 (s*a^2) := by
  have hm : 0 ≤ min 1 (s/4) := by positivity
  by_cases ha : a^2 ≤ 1/4
  · exact (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr ha)).trans
      (mul_nonneg (sq_nonneg _) (by positivity))
  · have hmin : min 1 (s/4) ≤ min 1 (s*a^2) := by
      apply min_le_min le_rfl
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge ha) hs
      linarith only [h]
    exact (mul_le_mul_of_nonneg_left (by linarith : a^2-1/4 ≤ a^2) hm).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hmin (sq_nonneg a))

end YauGap.Selection
