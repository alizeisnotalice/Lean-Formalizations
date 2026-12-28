module
public import R552.ActualSmallExponentComplete
public import R552.ActualLargeExponentComplete
public import R552.ActualExponentTwoComplete
public import R552.ActualDegreeOneMonotone
public import R552.ActualDegreeTwoFinal
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory

theorem actual_circle_log_derivative_pos {n:ℕ} (hn:2≤n) (p:StrictExponent) :
    0<deriv (fun q=>Real.log (denominator (n:ℝ) (circleMinimum n) q)) p := by
  rcases lt_trichotomy (p:ℝ) 2 with hp|hp|hp
  · exact actual_small_exponent_log_derivative_pos hn p hp
  · exact actual_exponent_two_log_derivative_pos (by omega) p hp
  · by_cases he:n=2
    · subst n
      exact actual_degree_two_log_derivative_pos p hp
    · exact actual_large_exponent_log_derivative_pos (by omega) he p hp

theorem literal_circle_normalized_derivative {n:ℕ} (hn:0<n) {p:ℝ} (hp:1<p) :
    deriv (normalizedCircleEvaluation n) p<0 := by
  by_cases he:n=1
  · subst n
    exact literal_degree_one_monotonicity.2 p hp
  · have hn2:2≤n := by omega
    let L : ℝ→ℝ := fun q=>Real.log (denominator (n:ℝ) (circleMinimum n) q)
    have hD : DifferentiableAt ℝ L p := (actual_root_log_derivative n hp).differentiableAt
    have hL : 0<deriv L p := actual_circle_log_derivative_pos hn2 ⟨p,hp⟩
    have hEq : (fun q=>Real.exp (-L q)) =ᶠ[𝓝 p] normalizedCircleEvaluation n := by
      filter_upwards [Ioi_mem_nhds hp] with q hq
      have hq0:0<q := zero_lt_one.trans hq
      have hC:=circleEvaluation_positive (n:=n) hq0
      have hb:0<1+(n:ℝ)*q/2 := by positivity
      have hden:0<denominator (n:ℝ) (circleMinimum n) q := by
        unfold denominator circleMinimum
        exact mul_pos hb (inv_pos.mpr hC)
      unfold L
      rw [Real.exp_neg,Real.exp_log hden,denominator,circleMinimum,mul_inv_rev,inv_inv,
        normalizedCircleEvaluation,div_eq_mul_inv]
      ring
    have H:=((hD.hasDerivAt.neg).exp).congr_of_eventuallyEq hEq.symm
    rw [H.deriv]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr hL)

theorem literal_circle_normalized_antitone {n:ℕ} (hn:0<n) :
    StrictAntiOn (normalizedCircleEvaluation n) (Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1)
  · have hC := (circleEvaluation_continuousOn n).mono (show Ici (1:ℝ)⊆Ioi 0 from fun q hq=>zero_lt_one.trans_le hq)
    exact hC.div (by fun_prop) (fun q hq=>by have hq0:0<q := zero_lt_one.trans_le hq; positivity)
  · rw [interior_Ici]
    exact fun p hp=>literal_circle_normalized_derivative hn hp

theorem literal_circle_main {n:ℕ} (hn:0<n) :
    StrictAntiOn (normalizedCircleEvaluation n) (Ici 1) ∧
      (∀ p:ℝ,1<p→deriv (normalizedCircleEvaluation n) p<0) ∧
      (∀ p:ℝ,1≤p→p<2→1+(n:ℝ)*p/2<circleEvaluation n p) ∧
      (circleEvaluation n 2=(n:ℝ)+1) ∧
      (∀ p:ℝ,2<p→circleEvaluation n p<1+(n:ℝ)*p/2) ∧
      (∃ p:ℝ,0<p∧p<1∧normalizedCircleEvaluation 1 p<normalizedCircleEvaluation 1 1) := by
  have hA:=literal_circle_normalized_antitone hn
  refine ⟨hA,fun p hp=>literal_circle_normalized_derivative hn hp,?_,
    circleEvaluation_two n,?_,literal_degree_one_counterexample⟩
  · intro p hp hpt
    have H:=hA hp (by norm_num : (2:ℝ)∈Ici 1) hpt
    rw [normalizedCircleEvaluation_two,normalizedCircleEvaluation,lt_div_iff₀ (by have h:0<p:=zero_lt_one.trans_le hp; positivity)] at H
    simpa using H
  · intro p hp
    have hp1 : p∈Ici (1:ℝ) := by change 1≤p; linarith
    have hp0:0<p := by linarith
    have hB : 0<1+(n:ℝ)*p/2 := by positivity
    have H:=hA (by norm_num : (2:ℝ)∈Ici 1) hp1 hp
    rw [normalizedCircleEvaluation_two,normalizedCircleEvaluation,div_lt_iff₀ hB] at H
    simpa using H
end R552
