module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
Complex-sign witnesses on the four-point spectra in §10.
A Cayley chart reduces the circle upper bounds to real polynomial identities.
Only integer squares and the kernel's ring normalizer are needed to check
the two positivity certificates. The missing point is checked separately.
-/

noncomputable section
namespace R533.Phase
open Complex

def eval (k : ℕ) (a b c d z : ℂ) := a + b * z ^ k + c * z ^ 3 + d * z ^ 6

private lemma chart (z : ℂ) (hz : ‖z‖ = 1) :
    z = -1 ∨ ∃ t : ℝ, z * (1 - (t : ℂ) * I) = 1 + (t : ℂ) * I := by
  have hs := Complex.sq_norm_sub_sq_re z
  rw [hz] at hs
  by_cases h : 1 + z.re = 0
  · left
    have hr : z.re = -1 := by linarith
    have hi : z.im = 0 := by nlinarith
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  · right
    refine ⟨z.im / (1 + z.re), ?_⟩
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        sub_im, one_im, add_re]
      simp only [mul_zero, mul_one, add_zero, sub_zero, zero_sub]
      field_simp [h]
      nlinarith
    · simp only [mul_re, sub_re, one_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
        sub_im, one_im, add_im]
      simp only [mul_zero, mul_one, add_zero, sub_zero, zero_sub]
      field_simp [h]
      nlinarith

private lemma transfer (z : ℂ) (hz : ‖z‖ = 1)
    (P : ℂ → ℂ) (u v : ℝ → ℝ) (p M : ℝ) (hM : 0 ≤ M)
    (hneg : (p * ‖P (-1)‖) ^ 2 ≤ M ^ 2)
    (hexp : ∀ t : ℝ, z * (1 - (t : ℂ) * I) = 1 + (t : ℂ) * I →
      P z * (1 - (t : ℂ) * I) ^ 6 = ↑(u t) + ↑(v t) * I)
    (hcert : ∀ t : ℝ, p ^ 2 * (u t ^ 2 + v t ^ 2) ≤ M ^ 2 * (1 + t ^ 2) ^ 6) :
    p * ‖P z‖ ≤ M := by
  refine le_of_sq_le_sq ?_ hM
  rcases chart z hz with rfl | ⟨t, ht⟩
  · exact hneg
  have ht' : ‖(1 : ℂ) - ↑t * I‖ ^ 2 = 1 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have he := congrArg (fun w : ℂ => ‖w‖ ^ 2) (hexp t ht)
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm 6 2, pow_mul, ht',
    Complex.sq_norm (↑(u t) + ↑(v t) * I), Complex.normSq_add_mul_I] at he
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (1 + t ^ 2) ^ 6 by positivity)
  rw [mul_pow, mul_assoc, he]
  exact hcert t

private lemma norm_lower (a b x : ℝ) (h : x ^ 2 ≤ a ^ 2 + b ^ 2) :
    x ≤ ‖(a : ℂ) + (b : ℂ) * I‖ :=
  le_of_sq_le_sq (by rw [Complex.sq_norm, Complex.normSq_add_mul_I]; exact h) (norm_nonneg _)

set_option maxHeartbeats 4000000

private def x0136 (t : ℝ) := -118546 + 196380 * t - 3233480 * t ^ 2 - 654600 * t ^ 3 - 324770 * t ^ 4 + 196380 * t ^ 5 - 312460 * t ^ 6
private def y0136 (t : ℝ) := -65577 - 3549370 * t + 392409 * t ^ 2 + 9943540 * t ^ 3 - 589491 * t ^ 4 - 2416754 * t ^ 5 - 117 * t ^ 6

private lemma sos0136 (t : ℝ) :
    14143 ^ 2 * (x0136 t ^ 2 + y0136 t ^ 2) ≤ 9999989999 ^ 2 * (1 + t ^ 2) ^ 6 := by
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤
        (-9648882424 + 2764746956 * t + 110356381438 * t ^ 2 - 8830714730 * t ^ 3 - 109816210262 * t ^ 4 + 1361911812 * t ^ 5 + 8970566311 * t ^ 6) ^ 2 +
        (1796557769 - 8473870453 * t - 5705018694 * t ^ 2 + 45564137235 * t ^ 3 + 2287745347 * t ^ 4 - 36766156160 * t ^ 5) ^ 2 +
        99995040914448 +
        600009018879065 * t ^ 2 +
        1499942638066844 * t ^ 4 +
        2000033004555745 * t ^ 6 +
        1499838028317570 * t ^ 8 +
        600022420700094 * t ^ 10 +
        99991879050305 * t ^ 12 +
        1879479211 * (1 + t) ^ 2 +
        21446221555 * (t - t ^ 2) ^ 2 +
        9884423729 * (t ^ 2 + t ^ 3) ^ 2 +
        15732682053 * (t ^ 3 - t ^ 4) ^ 2 +
        27538523428 * (t ^ 4 + t ^ 5) ^ 2 +
        3567770214 * (t ^ 5 - t ^ 6) ^ 2 := by positivity
    _ = _ := by unfold x0136 y0136; ring

/-- A uniform upper bound on the input polynomial, including the omitted chart point. -/
theorem input0136 (z : ℂ) (hz : ‖z‖ = 1) :
    14143 * ‖eval 1 297067 141577 (-357080 - 32847 * I) (-200110 - 32730 * I) z‖ ≤ 9999989999 := by
  refine transfer z hz (eval 1 297067 141577 (-357080 - 32847 * I) (-200110 - 32730 * I)) x0136 y0136 14143 9999989999 (by norm_num) ?_ ?_ sos0136
  · rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    norm_num [eval]
  · intro t ht
    let w : ℂ := 1 - (t : ℂ) * I
    let s : ℂ := 1 + (t : ℂ) * I
    change z * w = s at ht
    calc
      _ = 297067 * w ^ 6 + 141577 * (z * w) ^ 1 * w ^ 5 +
          (-357080 - 32847 * I) * (z * w) ^ 3 * w ^ 3 + (-200110 - 32730 * I) * (z * w) ^ 6 := by
            change eval 1 297067 141577 (-357080 - 32847 * I) (-200110 - 32730 * I) z * w ^ 6 = _
            unfold eval
            ring
      _ = _ := by
        rw [ht]
        unfold w s x0136 y0136
        push_cast
        linear_combination ((-196380 * (t : ℂ) + 3233480 * (t : ℂ) ^ 2 + 654600 * (t : ℂ) ^ 3 + 324770 * (t : ℂ) ^ 4 - 196380 * (t : ℂ) ^ 5 + 312460 * (t : ℂ) ^ 6) * I ^ 0 +
        (-392409 * (t : ℂ) ^ 2 - 9943540 * (t : ℂ) ^ 3 + 589491 * (t : ℂ) ^ 4 + 2416754 * (t : ℂ) ^ 5 + 117 * (t : ℂ) ^ 6) * I ^ 1 +
        (-654600 * (t : ℂ) ^ 3 - 324770 * (t : ℂ) ^ 4 + 196380 * (t : ℂ) ^ 5 - 312460 * (t : ℂ) ^ 6) * I ^ 2 +
        (-589491 * (t : ℂ) ^ 4 - 2416754 * (t : ℂ) ^ 5 - 117 * (t : ℂ) ^ 6) * I ^ 3 +
        (-196380 * (t : ℂ) ^ 5 + 312460 * (t : ℂ) ^ 6) * I ^ 4 +
        (117 * (t : ℂ) ^ 6) * I ^ 5) * Complex.I_sq

/-- Strict witness for the quotient on the full circle. -/
theorem witness0136 :
    ∃ (a b c d : ℂ) (M : ℝ), 0 < M ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖eval 1 a b c d z‖ ≤ M) ∧
      (14143 / 10000 : ℝ) * M < ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  refine ⟨297067, 141577, (-357080 - 32847 * I), (-200110 - 32730 * I), 9999989999 / 14143, by norm_num, ?_, ?_⟩
  · intro z hz
    linarith [input0136 z hz]
  · have h0 : (297067 : ℝ) ≤ ‖(297067 : ℂ)‖ := by
      simp
    have h1 : (141577 : ℝ) ≤ ‖(141577 : ℂ)‖ := by
      simp
    have h2 : (358587 : ℝ) ≤ ‖((-357080 - 32847 * I) : ℂ)‖ := by
      simpa [sub_eq_add_neg] using norm_lower (-357080) (-32847) 358587 (by norm_num)
    have h3 : (202768 : ℝ) ≤ ‖((-200110 - 32730 * I) : ℂ)‖ := by
      simpa [sub_eq_add_neg] using norm_lower (-200110) (-32730) 202768 (by norm_num)
    linarith

private def x0236 (t : ℝ) := 6088829 + 8669388 * t - 55293509 * t ^ 2 - 28897960 * t ^ 3 + 64290191 * t ^ 4 + 8669388 * t ^ 5 - 3089935 * t ^ 6
private def y0236 (t : ℝ) := 3227929 - 3395324 * t + 35691951 * t ^ 2 + 5285160 * t ^ 3 - 7654989 * t ^ 4 - 3395324 * t ^ 5 + 6117725 * t ^ 6

private lemma sos0236 (t : ℝ) :
    2831 ^ 2 * (x0236 t ^ 2 + y0236 t ^ 2) ≤ 20000017999 ^ 2 * (1 + t ^ 2) ^ 6 := by
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤
        (-4090308897 + 73818250761 * t + 48584687345 * t ^ 2 - 259914825528 * t ^ 3 - 65513253677 * t ^ 4 + 78658079180 * t ^ 5 + 4845891857 * t ^ 6) ^ 2 +
        (-1609853526 + 20673954611 * t + 69648638429 * t ^ 2 + 1797199186 * t ^ 3 - 81413138055 * t ^ 4 - 9367169882 * t ^ 5) ^ 2 +
        40000062193543501 +
        240000351661022205 * t ^ 2 +
        600000749504435073 * t ^ 4 +
        800001369707357913 * t ^ 6 +
        600000794519139722 * t ^ 8 +
        240000340084896918 * t ^ 10 +
        40000041128670922 * t ^ 12 +
        11410905013 * (1 - t) ^ 2 +
        41010942668 * (t - t ^ 2) ^ 2 +
        129325948696 * (t ^ 2 + t ^ 3) ^ 2 +
        91408991469 * (t ^ 3 - t ^ 4) ^ 2 +
        112487896062 * (t ^ 4 + t ^ 5) ^ 2 +
        27492288780 * (t ^ 5 - t ^ 6) ^ 2 := by positivity
    _ = _ := by unfold x0236 y0236; ring

/-- A uniform upper bound on the input polynomial, including the omitted chart point. -/
theorem input0236 (z : ℂ) (hz : ‖z‖ = 1) :
    2831 * ‖eval 2 2200598 565555 (1499447 + 4672827 * I) (1823229 - 1444898 * I) z‖ ≤ 20000017999 := by
  refine transfer z hz (eval 2 2200598 565555 (1499447 + 4672827 * I) (1823229 - 1444898 * I)) x0236 y0236 2831 20000017999 (by norm_num) ?_ ?_ sos0236
  · rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    norm_num [eval]
  · intro t ht
    let w : ℂ := 1 - (t : ℂ) * I
    let s : ℂ := 1 + (t : ℂ) * I
    change z * w = s at ht
    calc
      _ = 2200598 * w ^ 6 + 565555 * (z * w) ^ 2 * w ^ 4 +
          (1499447 + 4672827 * I) * (z * w) ^ 3 * w ^ 3 + (1823229 - 1444898 * I) * (z * w) ^ 6 := by
            change eval 2 2200598 565555 (1499447 + 4672827 * I) (1823229 - 1444898 * I) z * w ^ 6 = _
            unfold eval
            ring
      _ = _ := by
        rw [ht]
        unfold w s x0236 y0236
        push_cast
        linear_combination ((-8669388 * (t : ℂ) + 55293509 * (t : ℂ) ^ 2 + 28897960 * (t : ℂ) ^ 3 - 64290191 * (t : ℂ) ^ 4 - 8669388 * (t : ℂ) ^ 5 + 3089935 * (t : ℂ) ^ 6) * I ^ 0 +
        (-35691951 * (t : ℂ) ^ 2 - 5285160 * (t : ℂ) ^ 3 + 7654989 * (t : ℂ) ^ 4 + 3395324 * (t : ℂ) ^ 5 - 6117725 * (t : ℂ) ^ 6) * I ^ 1 +
        (-28897960 * (t : ℂ) ^ 3 + 64290191 * (t : ℂ) ^ 4 + 8669388 * (t : ℂ) ^ 5 - 3089935 * (t : ℂ) ^ 6) * I ^ 2 +
        (-7654989 * (t : ℂ) ^ 4 - 3395324 * (t : ℂ) ^ 5 + 6117725 * (t : ℂ) ^ 6) * I ^ 3 +
        (-8669388 * (t : ℂ) ^ 5 + 3089935 * (t : ℂ) ^ 6) * I ^ 4 +
        (-6117725 * (t : ℂ) ^ 6) * I ^ 5) * Complex.I_sq

/-- Strict witness for the quotient on the full circle. -/
theorem witness0236 :
    ∃ (a b c d : ℂ) (M : ℝ), 0 < M ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖eval 2 a b c d z‖ ≤ M) ∧
      (2831 / 2000 : ℝ) * M < ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  refine ⟨2200598, 565555, (1499447 + 4672827 * I), (1823229 - 1444898 * I), 20000017999 / 2831, by norm_num, ?_, ?_⟩
  · intro z hz
    linarith [input0236 z hz]
  · have h0 : (2200598 : ℝ) ≤ ‖(2200598 : ℂ)‖ := by
      simp
    have h1 : (565555 : ℝ) ≤ ‖(565555 : ℂ)‖ := by
      simp
    have h2 : (4907509 : ℝ) ≤ ‖((1499447 + 4672827 * I) : ℂ)‖ := by
      simpa [sub_eq_add_neg] using norm_lower (1499447) (4672827) 4907509 (by norm_num)
    have h3 : (2326347 : ℝ) ≤ ‖((1823229 - 1444898 * I) : ℂ)‖ := by
      simpa [sub_eq_add_neg] using norm_lower (1823229) (-1444898) 2326347 (by norm_num)
    linarith

end R533.Phase
