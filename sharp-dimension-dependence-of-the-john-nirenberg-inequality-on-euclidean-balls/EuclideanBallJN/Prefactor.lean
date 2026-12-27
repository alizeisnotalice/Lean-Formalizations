module

public import EuclideanBallJN.Denominators

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}

theorem Ball.prob_univ (B : Ball d) : B.prob univ = 1 := by
  rw [Ball.prob, inter_univ]
  exact div_self B.mass_pos.ne'

theorem Ball.prob_union (B : Ball d) (E F : Set (Point d)) :
    B.prob (E ∪ F) ≤ B.prob E + B.prob F := by
  simp only [Ball.prob, inter_union_distrib_left, ← add_div]
  exact div_le_div_of_nonneg_right (measureReal_union_le _ _) B.mass_pos.le

theorem tail_markov {t : ℝ} (ht : 0 < t)
    (hi : Integrable f (volume.restrict Q.region)) (h : osc .one Q f ≤ 1) :
    tail Q f t ≤ 1 / t := by
  let u (x : Point d) := |f x - mean Q f|
  have hui : Integrable u (volume.restrict Q.region) := (hi.sub (integrable_const _)).abs
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => show 0 ≤ u x from abs_nonneg _)) hui t
  rw [Measure.real, Measure.restrict_apply' Q.meas, inter_comm] at hm
  have hμ : mean Q u ≤ 1 := h
  rw [mean_eq, div_le_iff₀ Q.mass_pos, one_mul] at hμ
  refine le_trans (Q.prob_mono (E := {x | t < u x}) (F := {x | t ≤ u x})
    (fun x hx => show t ≤ u x from (show t < u x from hx).le)) ?_
  rw [Ball.prob, div_le_div_iff₀ Q.mass_pos ht, one_mul, mul_comm]
  exact hm.trans hμ

/-- A large shift forces the auxiliary tail to occupy at least half the ball. -/
theorem tail_recenter {t : ℝ} (ht : 4 ≤ t) (a : ℝ)
    (hi : Integrable f (volume.restrict Q.region)) (h : osc .one Q f ≤ 1) :
    tail Q f t ≤ 2 * Q.prob {x | t/4 < |f x - a|} := by
  let E := {x | t/4 < |f x - a|}
  by_cases ha : |mean Q f - a| ≤ 3*t/4
  · have hs : {x | t < |f x - mean Q f|} ⊆ E := by
      intro x hx
      change t < |f x - mean Q f| at hx
      change t/4 < |f x - a|
      have htri := abs_sub_le (f x) a (mean Q f)
      rw [abs_sub_comm a] at htri
      linarith
    have hp : 0 ≤ Q.prob E := div_nonneg measureReal_nonneg Q.mass_pos.le
    exact le_trans (Q.prob_mono hs) (by change Q.prob E ≤ 2 * Q.prob E; linarith)
  · let F := {x | t/2 < |f x - mean Q f|}
    have hs : univ ⊆ E ∪ F := by
      intro x _
      change t/4 < |f x - a| ∨ t/2 < |f x - mean Q f|
      have htri := abs_sub_le (mean Q f) (f x) a
      rw [abs_sub_comm (mean Q f) (f x)] at htri
      by_cases hx : t/4 < |f x - a|
      · exact .inl hx
      · right; linarith
    have hp := (Q.prob_mono hs).trans (Q.prob_union E F)
    rw [Q.prob_univ] at hp
    have hF : Q.prob F ≤ 1/2 :=
      (tail_markov (show 0 < t/2 by linarith) hi h).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
    apply le_trans (Q.prob_le_one _)
    change 1 ≤ 2 * Q.prob E
    linarith

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

theorem log_ratio {t T : ℝ} (ht : 4 ≤ t) (hT : t ≤ T) :
    log (2*T) ≤ T/t * log (2*t) := by
  have ht' : 0 < t := by linarith
  have h₁ : 1 ≤ log (2*t) := by
    apply le_trans _ (Real.log_le_log (show (0:ℝ) < 2*2 by norm_num)
      (show (2:ℝ)*2 ≤ 2*t by linarith))
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith [half_le_log_two]
  have h₂ : 1 ≤ T/t := (one_le_div ht').2 hT
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < T/t by linarith)
  rw [show 2*T = T/t * (2*t) by field_simp,
    Real.log_mul (by linarith) (by positivity)]
  nlinarith

/-- Fixed prefactor estimate with a free cutoff T. -/
theorem fixed_prefactor {S D K T : ℝ}
    (hS : 1 ≤ S) (hK : 0 < K) (hD : 8*S ≤ D)
    (hT : 8*S * log K ≤ T) (hTD : T ≤ D * log (2*T))
    (hi : Integrable f (volume.restrict Q.region)) (h : osc .one Q f ≤ 1)
    (a : ℝ) (aux : ∀ u : ℝ, 0 < u → Q.prob {x | u < |f x - a|} ≤ K * exp (-u/S))
    (t : ℝ) (ht : 0 < t) : tail Q f t ≤ 2 * exp (-t/D) := by
  have hDp : 0 < D := by linarith
  have hSp : 0 < S := by linarith
  have hx : 2 * exp (-t/D) = exp (log 2 - t/D) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), neg_div]
  rw [hx]
  by_cases ht4 : 4 ≤ t
  · by_cases htT : t ≤ T
    · have hlog := log_ratio ht4 htT
      have hmul : T ≤ D * (T/t * log (2*t)) :=
        hTD.trans (mul_le_mul_of_nonneg_left hlog hDp.le)
      have hTp : 0 < T := ht.trans_le htT
      have hh : t/D ≤ log (2*t) := by
        apply (div_le_iff₀ hDp).2
        field_simp at hmul
        simpa [mul_comm] using hmul
      apply (tail_markov ht hi h).trans
      rw [← Real.log_le_iff_le_exp (by positivity), one_div, Real.log_inv]
      rw [Real.log_mul (by norm_num) ht.ne'] at hh
      linarith
    · have hlarge : log K ≤ t/(8*S) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hT.trans (le_of_not_ge htT)
      have hdiv := div_le_div_of_nonneg_left ht.le (show 0 < 8*S by positivity) hD
      apply (tail_recenter ht4 a hi h).trans
      apply le_trans (mul_le_mul_of_nonneg_left (aux (t/4) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hK.ne' (by positivity), Real.log_exp]
      rw [show -(t/4)/S = -(2*(t/(8*S))) by ring]
      linarith
  · apply le_trans (Q.prob_le_one _)
    apply Real.one_le_exp_iff.mpr
    have hsmall : t/D ≤ 1/2 := by
      rw [div_le_iff₀ hDp]
      linarith
    linarith [half_le_log_two]

end EuclideanBallJN
