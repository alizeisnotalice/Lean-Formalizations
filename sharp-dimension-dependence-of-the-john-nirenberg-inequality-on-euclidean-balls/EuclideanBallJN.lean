module

public import EuclideanBallJN.Exponent
public import EuclideanBallJN.GlobalUpper
public import EuclideanBallJN.LocalUpper

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

open Filter

theorem local_one_lower {d : ℕ} (hd : 1048576 ≤ d) :
    ENNReal.ofReal ((1/66048) * √(d:ℝ)) ≤ best .parent .one d := local_lower .one hd

theorem local_two_lower {d : ℕ} (hd : 1048576 ≤ d) :
    ENNReal.ofReal ((1/66048) * √(d:ℝ)) ≤ best .parent .two d := local_lower .two hd

theorem global_one_lower :
    ∀ᶠ d : ℕ in atTop, ENNReal.ofReal ((1/8192) * (log d / log (log d))) ≤ best .whole .one d :=
  global_lower .one

theorem global_two_lower :
    ∀ᶠ d : ℕ in atTop, ENNReal.ofReal ((1/8192) * (log d / log (log d))) ≤ best .whole .two d :=
  global_lower .two

/-- All four estimates with the same normalization and the original quantifiers. -/
theorem euclidean_ball_orders :
    SharpOrder .parent .one localRate ∧ SharpOrder .parent .two localRate ∧
    SharpOrder .whole .one globalRate ∧ SharpOrder .whole .two globalRate :=
  ⟨local_one, local_two, global_one, global_two⟩

/-- Uniform form of the main theorem. The dimension threshold and all
four numerical factors are independent of the real exponent. -/
theorem sharp_dimension_dependence :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      ENNReal.ofReal ((1 / 66048) * localRate d) ≤ denominator .parent p d ∧
      denominator .parent p d ≤ ENNReal.ofReal (64000000 * localRate d) ∧
      ENNReal.ofReal ((1 / 8192) * globalRate d) ≤ denominator .whole p d ∧
      denominator .whole p d ≤ ENNReal.ofReal (65536 * globalRate d) := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp global_two_lower
  refine ⟨max n 1048576, fun d hd p hp hp' => ?_⟩
  obtain ⟨hd₁, hd₂⟩ := max_le_iff.mp hd
  have hd₃ : 16 ≤ d := by omega
  have hl := endpoint_comparison .parent d hp hp'
  have hg := endpoint_comparison .whole d hp hp'
  have hu := (local_rough hd₃).admissible hd₃ (by norm_num)
  have hv := (global_rough (d := d) (by omega)).admissible hd₃ (by norm_num)
  have lp : 0 < localRate d := zero_lt_one.trans_le (localRate_ge hd₃)
  have gp : 0 < globalRate d := zero_lt_one.trans_le (globalRate_ge hd₃)
  refine ⟨(local_two_lower hd₂).trans hl.1, hl.2.trans ?_, (hn d hd₁).trans hg.1, hg.2.trans ?_⟩
  · change Admissible .parent .one d (64 * 1000000 * localRate d) at hu
    norm_num at hu
    exact best_le (by positivity) hu
  · change Admissible .whole .one d (64 * 1024 * globalRate d) at hv
    norm_num at hv
    exact best_le (by positivity) hv

end EuclideanBallJN
