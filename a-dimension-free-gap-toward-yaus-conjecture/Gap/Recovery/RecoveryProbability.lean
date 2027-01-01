module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory

variable {Ω V : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V]

private theorem measureReal_threshold_norm_sq_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → V) {a : ℝ} (ha : 0 < a) (hf : Integrable (fun x => ‖f x‖^2) μ) :
    μ.real {x | a < ‖f x‖} ≤ (∫ x, ‖f x‖^2 ∂μ)/a^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) ?_) (sq_nonneg a)).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hf _)
  exact fun x hx => pow_le_pow_left₀ ha.le (le_of_lt hx) 2

private theorem measureReal_threshold_norm_le (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → V) {a : ℝ} (ha : 0 < a) (hf : Integrable (fun x => ‖f x‖) μ) :
    μ.real {x | a < ‖f x‖} ≤ (∫ x, ‖f x‖ ∂μ)/a := by
  apply (le_div_iff₀ ha).2
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) ?_) ha.le).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hf _)
  intro x hx
  change a ≤ ‖f x‖
  exact le_of_lt hx

/-- The probability estimate used after the exact short-time formula.
Two errors are controlled in square mean, the sum of the heated fields
is controlled in absolute mean, and the cutoff disagreement is discarded. -/
theorem short_time_probability_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    {H Y₀ Y D E A : Ω → V} {B : Set Ω}
    (hIdentity : ∀ᵐ x ∂μ, H x = Y₀ x-Y x + D x + E x-A x)
    (hAgree : ∀ᵐ x ∂μ, x ∉ B → Y₀ x = Y x) {η : ℝ} (hη : 0 < η)
    (hD : Integrable (fun x => ‖D x‖^2) μ) (hA : Integrable (fun x => ‖A x‖^2) μ)
    (hE : Integrable (fun x => ‖E x‖) μ) :
    μ.real {x | η < ‖H x‖} ≤ μ.real B +
      (9/η^2)*((∫ x,‖D x‖^2 ∂μ)+(∫ x,‖A x‖^2 ∂μ)) + (3/η)*(∫ x,‖E x‖ ∂μ) := by
  let Bd := {x | η/3 < ‖D x‖}
  let Ba := {x | η/3 < ‖A x‖}
  let Be := {x | η/3 < ‖E x‖}
  let U := (B ∪ Bd) ∪ (Ba ∪ Be)
  have he : {x | η < ‖H x‖} ≤ᵐ[μ] U := by
    filter_upwards [hIdentity,hAgree] with x hIx hAx hx
    by_contra hU
    have hAtoms : x ∉ B ∧ x ∉ Bd ∧ x ∉ Ba ∧ x ∉ Be := by
      simpa only [U,mem_union,not_or,and_assoc] using hU
    have hD₀ : ‖D x‖ ≤ η/3 := le_of_not_gt hAtoms.2.1
    have hA₀ : ‖A x‖ ≤ η/3 := le_of_not_gt hAtoms.2.2.1
    have hE₀ : ‖E x‖ ≤ η/3 := le_of_not_gt hAtoms.2.2.2
    have h : ‖H x‖ ≤ ‖D x‖+‖E x‖+‖A x‖ := by
      rw [hIx,hAx hAtoms.1,sub_self,zero_add]
      exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    change η < ‖H x‖ at hx
    linarith only [h,hD₀,hA₀,hE₀,hx]
  have hU : μ.real {x | η < ‖H x‖} ≤ μ.real U :=
    ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono_ae he)
  have hUnion : μ.real U ≤ (μ.real B+μ.real Bd)+(μ.real Ba+μ.real Be) :=
    (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
  have ha : 0 < η/3 := by positivity
  have hD₁ := measureReal_threshold_norm_sq_le μ D ha hD
  have hA₁ := measureReal_threshold_norm_sq_le μ A ha hA
  have hE₁ := measureReal_threshold_norm_le μ E ha hE
  have hEq (u : ℝ) : u/(η/3)^2 = (9/η^2)*u := by field_simp <;> ring
  have hEq' (u : ℝ) : u/(η/3) = (3/η)*u := by field_simp <;> ring
  rw [hEq] at hD₁ hA₁
  rw [hEq'] at hE₁
  change μ.real Bd ≤ _ at hD₁
  change μ.real Ba ≤ _ at hA₁
  change μ.real Be ≤ _ at hE₁
  linarith only [hU,hUnion,hD₁,hA₁,hE₁]

end YauGap.Recovery
