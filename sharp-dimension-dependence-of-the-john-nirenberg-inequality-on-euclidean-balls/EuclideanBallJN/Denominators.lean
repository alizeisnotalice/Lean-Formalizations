module

public import EuclideanBallJN.Balls

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem best_le {D : ℝ} (hD : 0 < D) (h : Admissible s p d D) :
    best s p d ≤ ENNReal.ofReal D :=
  iInf_le_of_le D (iInf_le_of_le hD (iInf_le_of_le h le_rfl))

theorem le_best {x : ℝ} (h : ∀ D : ℝ, 0 < D → Admissible s p d D → x ≤ D) :
    ENNReal.ofReal x ≤ best s p d :=
  le_iInf fun D => le_iInf fun hD => le_iInf fun ha => ENNReal.ofReal_le_ofReal (h D hD ha)

theorem Admissible.second {D : ℝ} (h : Admissible s .one d D) :
    Admissible s .two d D := by
  intro Q f hf hN
  exact h Q f hf.first ((seminorm_one_le_two hf).trans hN)

theorem best_two_le_one (s : Domain) (d : ℕ) : best s .two d ≤ best s .one d :=
  le_iInf fun _ => le_iInf fun hD => le_iInf fun ha => best_le hD (Admissible.second ha)

theorem Admissible.whole {D : ℝ} (h : Admissible .parent p d D) :
    Admissible .whole p d D := by
  intro Q f hf hN
  refine h Q f (hf Q) (seminorm_unit_iff.mpr ?_)
  exact fun B _ => (seminorm_unit_iff.mp hN) B trivial

theorem best_whole_le_parent (p : Moment) (d : ℕ) :
    best .whole p d ≤ best .parent p d :=
  le_iInf fun _ => le_iInf fun hD => le_iInf fun ha => best_le hD (Admissible.whole ha)

/-- The same constants work for both exponents. -/
theorem sharp_orders {rate : ℕ → ℝ} {c C : ℝ} {n : ℕ}
    (hc : 0 < c) (hcC : c ≤ C)
    (hr : ∀ d, n ≤ d → 0 < rate d)
    (lower : ∀ d, n ≤ d → ENNReal.ofReal (c * rate d) ≤ best s .two d)
    (upper : ∀ d, n ≤ d → Admissible s .one d (C * rate d)) :
    SharpOrder s .one rate ∧ SharpOrder s .two rate := by
  have U (d : ℕ) (hd : n ≤ d) :=
    best_le (mul_pos (hc.trans_le hcC) (hr d hd)) (upper d hd)
  exact ⟨⟨c, C, hc, hcC, n, fun d hd =>
    ⟨hr d hd, (lower d hd).trans (best_two_le_one s d), U d hd⟩⟩,
    ⟨c, C, hc, hcC, n, fun d hd =>
    ⟨hr d hd, lower d hd, (best_two_le_one s d).trans (U d hd)⟩⟩⟩

theorem SharpOrder.eventually_finite_pos {rate : ℕ → ℝ} (h : SharpOrder s p rate) :
    ∃ n : ℕ, ∀ d : ℕ, n ≤ d → 0 < best s p d ∧ best s p d < ∞ := by
  obtain ⟨c, C, hc, _, n, h⟩ := h
  refine ⟨n, fun d hd => ?_⟩
  obtain ⟨hr, hl, hu⟩ := h d hd
  exact ⟨(ENNReal.ofReal_pos.mpr (mul_pos hc hr)).trans_le hl, hu.trans_lt ENNReal.ofReal_lt_top⟩

theorem lower_of_tail {b t : ℝ} (hf : space s p Q f) (hN : seminorm s p Q f ≤ 1)
    (ht : 0 < t) (hb : 0 < b) (h : b ≤ tail Q f t) :
    ENNReal.ofReal (t / log (2 / b)) ≤ best s p d := by
  have hb1 : b ≤ 1 := h.trans (Q.prob_le_one _)
  have hl : 0 < log (2 / b) := Real.log_pos ((one_lt_div hb).2 (by linarith))
  apply le_best
  intro D hD hgood
  have he := h.trans (hgood Q f hf hN t ht)
  rw [neg_div, Real.exp_neg, ← div_eq_mul_inv] at he
  have htD : t / D ≤ log (2 / b) :=
    (Real.le_log_iff_exp_le (by positivity)).2
      ((le_div_iff₀ hb).2 (by rw [mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).mp he))
  rw [div_le_iff₀ hl, mul_comm]
  exact (div_le_iff₀ hD).mp htD

theorem space.const_mul (hf : space s p Q f) (c : ℝ) :
    space s p Q (fun x => c * f x) := by
  cases s with
  | parent => exact MemLp.const_mul hf c
  | whole => exact fun B => (hf B).const_mul c

theorem osc_two_scale (B : Ball d) (f : Point d → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    osc .two B (fun x => a * f x) = a * osc .two B f := by
  simp only [osc, mean_smul, ← mul_sub, mul_pow]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

/-- A plateau of relative mass at least b forces a lower bound on the denominator. -/
theorem lower_of_plateau {K H b : ℝ} {E : Set (Point d)}
    (hK : 0 < K) (hH : 0 < H) (hb : 0 < b)
    (hf : space s .two Q f) (hN : ∀ B, tests s Q B → osc .two B f ≤ K)
    (hm : |mean Q f| ≤ H / 4)
    (hE : b ≤ Q.prob E) (hF : ∀ x ∈ E, f x = H) :
    ENNReal.ofReal ((H / (2*K)) / log (2 / b)) ≤ best s .two d := by
  refine lower_of_tail (hf.const_mul K⁻¹) (seminorm_unit_iff.mpr ?_) (by positivity) hb ?_
  · intro B hB
    rw [osc_two_scale B f (by positivity), inv_mul_le_iff₀ hK, mul_one]
    exact hN B hB
  · refine hE.trans (Q.prob_mono ?_)
    intro x hx
    change H / (2*K) < |K⁻¹ * f x - mean Q (fun y => K⁻¹ * f y)|
    rw [hF x hx, mean_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK)]
    have ht : H / 2 < |H - mean Q f| := by
      linarith [le_abs_self (H - mean Q f), le_abs_self (mean Q f)]
    rw [show H / (2*K) = K⁻¹ * (H/2) by field_simp]
    exact mul_lt_mul_of_pos_left ht (inv_pos.mpr hK)

end EuclideanBallJN
