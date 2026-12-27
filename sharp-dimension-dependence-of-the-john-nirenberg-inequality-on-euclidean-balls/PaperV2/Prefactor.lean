module

public import EuclideanBallJN.Prefactor

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace EuclideanBallJN.PaperV2
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : Ω → ℝ}

def probTail (P : Measure Ω) (X : Ω → ℝ) (a t : ℝ) : ℝ :=
  P.real {w | t < |X w - a|}

private theorem markov {t μ : ℝ} (ht : 0 < t) (hi : Integrable X P)
    (h : (∫ w, |X w - μ| ∂P) ≤ 1) : probTail P X μ t ≤ 1/t := by
  let u (w : Ω) := |X w - μ|
  have hui : Integrable u P := (hi.sub (integrable_const _)).abs
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun w => show 0 ≤ u w from abs_nonneg _)) hui t
  refine le_trans (measureReal_mono (μ := P) (s₁ := {w | t < u w}) (s₂ := {w | t ≤ u w})
    (fun w hw => show t ≤ u w from (show t < u w from hw).le)) ?_
  rw [le_div_iff₀ ht, mul_comm]
  exact hm.trans h

private theorem probLeOne (E : Set Ω) : P.real E ≤ 1 := by
  have h := measureReal_mono (μ := P) (subset_univ E)
  simpa using h

private theorem recenter {t μ : ℝ} (ht : 4 ≤ t) (a : ℝ)
    (hi : Integrable X P) (h : (∫ w, |X w - μ| ∂P) ≤ 1) :
    probTail P X μ t ≤ 2 * P.real {x | t/4 < |X x - a|} := by
  let E : Set Ω := {x | t/4 < |X x - a|}
  by_cases ha : |μ - a| ≤ 3*t/4
  · have hs : {x | t < |X x - μ|} ⊆ E := by
      intro x hx
      change t < |X x - μ| at hx
      change t/4 < |X x - a|
      have htri := abs_sub_le (X x) a (μ)
      rw [abs_sub_comm a] at htri
      linarith
    have hp : 0 ≤ P.real E := measureReal_nonneg
    exact le_trans (measureReal_mono (μ := P) hs) (by change P.real E ≤ 2 * P.real E; linarith)
  · let F : Set Ω := {x | t/2 < |X x - μ|}
    have hs : univ ⊆ E ∪ F := by
      intro x _
      change t/4 < |X x - a| ∨ t/2 < |X x - μ|
      have htri := abs_sub_le (μ) (X x) a
      rw [abs_sub_comm (μ) (X x)] at htri
      by_cases hx : t/4 < |X x - a|
      · exact .inl hx
      · right; linarith
    have hp := (measureReal_mono (μ := P) hs).trans (measureReal_union_le E F)
    simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hp
    change 1 ≤ P.real E + P.real F at hp
    have hF : P.real F ≤ 1/2 :=
      (markov (show 0 < t/2 by linarith) hi h).trans
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
    apply le_trans (probLeOne _)
    change 1 ≤ 2 * P.real E
    linarith

private theorem freeCutoff {S D K T μ : ℝ}
    (hS : 1 ≤ S) (hK : 0 < K) (hD : 8*S ≤ D)
    (hT : 8*S * log K ≤ T) (hTD : T ≤ D * log (2*T))
    (hi : Integrable X P) (h : (∫ w, |X w - μ| ∂P) ≤ 1)
    (a : ℝ) (aux : ∀ u : ℝ, 0 < u → P.real {x | u < |X x - a|} ≤ K * exp (-u/S))
    (t : ℝ) (ht : 0 < t) : probTail P X μ t ≤ 2 * exp (-t/D) := by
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
      apply (markov ht hi h).trans
      rw [← Real.log_le_iff_le_exp (by positivity), one_div, Real.log_inv]
      rw [Real.log_mul (by norm_num) ht.ne'] at hh
      linarith
    · have hlarge : log K ≤ t/(8*S) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hT.trans (le_of_not_ge htT)
      have hdiv := div_le_div_of_nonneg_left ht.le (show 0 < 8*S by positivity) hD
      apply (recenter ht4 a hi h).trans
      apply le_trans (mul_le_mul_of_nonneg_left (aux (t/4) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))
      rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_mul hK.ne' (by positivity), Real.log_exp]
      rw [show -(t/4)/S = -(2*(t/(8*S))) by ring]
      linarith
  · apply le_trans (probLeOne _)
    apply Real.one_le_exp_iff.mpr
    have hsmall : t/D ≤ 1/2 := by
      rw [div_le_iff₀ hDp]
      linarith
    linarith [half_le_log_two]


/-- Manuscript Lemma 3.2, on an arbitrary probability space, with its explicit cutoff. -/
theorem prefactor_general {S K : ℝ} (hS : 1 ≤ S) (hK : 1 ≤ K)
    (hi : Integrable X P) (h : (∫ w, |X w - ∫ v, X v ∂P| ∂P) ≤ 1)
    (a : ℝ) (aux : ∀ u : ℝ, 0 < u → P.real {w | u < |X w - a|} ≤ K * exp (-u/S))
    (t : ℝ) (ht : 0 < t) :
    let T := 8*S*log (4*K)
    let D := max (8*S) (T/log (2*T))
    probTail P X (∫ v, X v ∂P) t ≤ 2 * exp (-t/D) := by
  dsimp only
  let T := 8*S*log (4*K)
  have hKp : 0 < K := by linarith
  have h4 : log 2 ≤ log (4*K) := log_le_log (by norm_num) (by linarith)
  have hT : 4 ≤ T := by dsimp [T]; nlinarith [half_le_log_two, mul_nonneg (sub_nonneg.mpr hS) (show 0 ≤ log (4*K) by linarith [half_le_log_two])]
  have hlog : 0 < log (2*T) := log_pos (by linarith)
  refine freeCutoff (P := P) (T := T) hS hKp (le_max_left _ _) ?_ ?_ hi h a aux t ht
  · exact mul_le_mul_of_nonneg_left (log_le_log hKp (by linarith)) (by positivity)
  · exact (div_le_iff₀ hlog).mp (le_max_right _ _)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end EuclideanBallJN.PaperV2
