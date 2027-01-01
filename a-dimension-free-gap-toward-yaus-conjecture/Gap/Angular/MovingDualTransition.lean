module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- The Gaussian cost of the high transition in (W16) is smaller than
every fixed power of the outer time. The logarithmic widening is governed
by 144/12=12, below the transition scale exponent 18. -/
theorem moving_dual_transition_gaussian_power {c P C₀ : ℝ} (hc : 0 < c) (hP : 0 ≤ P) :
    ∃ K > 0, ∀ {t z X : ℝ}, 0 < t → t ≤ 1 → 0 ≤ z → z ≤ t^(-(1/12:ℝ)) →
      18*(-Real.log t) ≤ X →
      Real.exp (-c*(max 0 (X-C₀-144*Real.log (1+z)))^2) ≤ K*t^P := by
  let a := P/6
  let b := C₀+144*Real.log 2
  let N := a*b+a^2/(4*c)
  refine ⟨Real.exp N,Real.exp_pos _,?_⟩
  intro t z X ht ht₁ hz hzT hX
  let x := -Real.log t
  let D := max 0 (X-C₀-144*Real.log (1+z))
  have hx : 0 ≤ x := neg_nonneg.mpr (Real.log_nonpos ht.le ht₁)
  have ha : 0 ≤ a := by unfold a; positivity
  have hZ₁ : 1 ≤ t^(-(1/12:ℝ)) := by
    rw [Real.rpow_def_of_pos ht]
    apply Real.one_le_exp
    rw [mul_neg]
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ht.le ht₁) (by norm_num))
  have hZ₂ : 1+z ≤ 2*t^(-(1/12:ℝ)) := by linarith only [hzT,hZ₁]
  have hLog := (Real.log_le_log_iff (by positivity : 0 < 1+z)
    (by positivity : 0 < 2*t^(-(1/12:ℝ)))).mpr hZ₂
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.rpow_pos_of_pos ht _).ne',
    Real.log_rpow ht] at hLog
  have hLo : 6*x ≤ D+b := by
    have hh : X-C₀-144*Real.log (1+z) ≤ D := le_max_right _ _
    unfold x b
    linarith only [hLog,hh,hX]
  have hLo' : P*x ≤ a*(D+b) := by
    have he := mul_le_mul_of_nonneg_left hLo ha
    unfold a at he ⊢
    nlinarith only [he]
  have hCp : a*D-c*D^2 ≤ a^2/(4*c) := by
    have he := sq_nonneg (2*c*D-a)
    apply (le_div_iff₀ (by positivity : 0 < 4*c)).2
    nlinarith only [he]
  have hE : -c*D^2 ≤ N-P*x := by
    unfold N
    nlinarith only [hLo',hCp]
  change Real.exp (-c*D^2) ≤ Real.exp N*t^P
  rw [Real.rpow_def_of_pos ht,← Real.exp_add]
  exact Real.exp_le_exp.mpr (hE.trans_eq (by unfold x; ring))

end YauGap.Geometry
