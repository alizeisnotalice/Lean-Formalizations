module

public import Gap.Recovery.BufferedChargeDetection
public import Gap.Recovery.PositiveTraceVector

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ENNReal ContDiff InnerProductSpace

variable {n : ℕ}

theorem integral_abs_le_sqrt_measure_mul_sqrt_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x,|f x| ∂μ) ≤ Real.sqrt (μ.real univ)*Real.sqrt (∫ x,f x^2 ∂μ) := by
  have h := integral_abs_mul_le_sqrt_mul_sqrt (memLp_const (1:ℝ) (μ := μ) (p := 2)) hf
  simpa only [abs_one,one_mul,one_pow,integral_const,smul_eq_mul,mul_one] using h

/-- The localized Hilbert–Schmidt cost of one corrected tensor in
the trace probe. The scale factor 1/s is the original M.27 budget. -/
theorem detector_tensor_cost_le {T : Amb n → End n} (hT : Continuous T)
    {χ : Amb n → ℝ} (hχ : Continuous χ)
    (hχ₀ : ∀ᵐ x ∂round n, 0 ≤ χ x ∧ χ x ≤ 1) {B : Set (Amb n)} (hB : MeasurableSet B)
    (hLoc : ∀ᵐ x ∂round n, x ∉ B → χ x = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1) :
    (∫ x,χ x*‖T x‖ ∂round n) ≤ Real.sqrt ((s/t)*(round n).real B) *
      Real.sqrt ((1/s)*(∫ x in B,hsSq (T x) ∂round n)) := by
  let κ := (round n).restrict B
  have hχκ : ∀ᵐ x ∂κ, 0 ≤ χ x ∧ χ x ≤ 1 := ae_restrict_of_ae hχ₀
  have hM : κ.real univ = (round n).real B := by simp [κ,measureReal_def]
  have hT₁ := memLp_roundSupport (round_support n) hT
  have hI : Integrable (fun x => χ x*‖T x‖) (round n) := (Smoothing.round_param n).integrable (hχ.mul hT.norm)
  have hLocEq : (∫ x,χ x*‖T x‖ ∂round n) = ∫ x,χ x*‖T x‖ ∂κ := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hLoc] with x hx
    by_cases h : x ∈ B <;> simp [h,hx]
  rw [hLocEq]
  have hCS := integral_abs_le_sqrt_measure_mul_sqrt_sq κ (hT₁.norm.restrict (s := B))
  simp only [abs_norm,hM] at hCS
  have hHS : (∫ x,‖T x‖^2 ∂κ) ≤ ∫ x,hsSq (T x) ∂κ :=
    integral_mono (hT₁.norm.integrable_sq.restrict (s := B))
      ((Smoothing.round_param n).integrable (continuous_hsSq.comp hT)).restrict
      (fun x => round_opNorm_sq_le_hsSq (T x))
  have hR := integral_mono_ae hI.restrict (hT₁.norm.integrable (by norm_num)).restrict
    (hχκ.mono fun x hx => mul_le_of_le_one_left (norm_nonneg _) hx.2)
  refine hR.trans (hCS.trans ?_)
  have hB₀ : 0 ≤ (round n).real B := ENNReal.toReal_nonneg
  have hV : 0 ≤ ∫ x,hsSq (T x) ∂κ := integral_nonneg fun x =>
    (sq_nonneg ‖T x‖).trans (round_opNorm_sq_le_hsSq _)
  have hAbs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHS) (Real.sqrt_nonneg ((round n).real B))
  refine hAbs.trans ?_
  rw [← Real.sqrt_mul hB₀,← Real.sqrt_mul (mul_nonneg (div_nonneg hs.le ht.le) hB₀)]
  apply Real.sqrt_le_sqrt
  change _ ≤ (s/t*(round n).real B)*(1/s*(∫ x,hsSq (T x) ∂κ))
  have hEq : (s/t*(round n).real B)*(1/s*(∫ x,hsSq (T x) ∂κ)) =
      ((round n).real B*(∫ x,hsSq (T x) ∂κ))/t := by field_simp
  rw [hEq,le_div_iff₀ ht]
  exact mul_le_of_le_one_right (mul_nonneg hB₀ hV) ht₁

/-- The derivative cost of the buffered detector has the M.25
area factor and the original cutoff energy. -/
theorem detector_buffered_derivative_cost :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} {ψ β : Amb n → ℝ}, ContDiff ℝ ∞ ψ → Continuous β →
      (∀ᵐ x ∂round n, 0 ≤ ψ x ∧ ψ x ≤ β x) → ∀ {s t γ : ℝ}, 0 < s → 0 < t → 0 ≤ γ →
      let B := {x | 0 < β x}
      let χ := detectorBufferedCutoff 2 ψ
      (2*s*γ/Real.sqrt t)*(∫ x,‖gradS χ x‖ ∂round n) ≤
        (2*K*γ)*Real.sqrt ((s/t)*(round n).real B) *
          Real.sqrt (s*(∫ x,‖gradS ψ x‖^2 ∂round n)) := by
  obtain ⟨K,hK,hGrad⟩ := detectorBufferedCutoff_gradient_uniform
  refine ⟨K,hK,?_⟩
  intro n ψ β hψ hβ hBounds s t γ hs ht hγ
  let B := {x | 0 < β x}
  let κ := (round n).restrict B
  let χ := detectorBufferedCutoff 2 ψ
  have hB : MeasurableSet B := measurableSet_lt measurable_const hβ.measurable
  have hLoc : ∀ᵐ x ∂round n, x ∉ B → gradS χ x = 0 := by
    filter_upwards [hBounds] with x hx hxB
    have hψx : ψ x = 0 := le_antisymm (hx.2.trans (le_of_not_gt hxB)) hx.1
    exact detectorBufferedCutoff_gradient_zero hψ (d := 2) (by rw [hψx]; norm_num)
  have hGradInt : (∫ x,‖gradS χ x‖ ∂round n) = ∫ x,‖gradS χ x‖ ∂κ := by
    rw [← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [hLoc] with x hx
    by_cases hxB : x ∈ B <;> simp [hxB,hx]
  have hPB := (memLp_roundSupport (round_support n) (contDiff_gradS hψ).continuous).norm
  have hCI : Integrable (fun x => ‖gradS χ x‖) κ :=
    ((Smoothing.round_param n).integrable (contDiff_gradS (detectorBufferedCutoff_smooth 2 hψ)).continuous.norm).restrict
  have hL := integral_mono_ae hCI ((hPB.integrable (by norm_num)).const_mul K).restrict
    (ae_of_all _ (hGrad n 2 hψ))
  rw [integral_const_mul] at hL
  have hCS := integral_abs_le_sqrt_measure_mul_sqrt_sq κ (hPB.restrict (s := B))
  have hM : κ.real univ = (round n).real B := by simp [κ,measureReal_def]
  simp only [abs_norm,hM] at hCS
  have hEnergy : (∫ x,‖gradS ψ x‖^2 ∂κ) ≤ ∫ x,‖gradS ψ x‖^2 ∂round n :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _ => sq_nonneg _) hPB.integrable_sq
  have hCut := hL.trans (mul_le_mul_of_nonneg_left (hCS.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) (Real.sqrt_nonneg _))) hK)
  change (2*s*γ/Real.sqrt t)*(∫ x,‖gradS χ x‖ ∂round n) ≤
    (2*K*γ)*Real.sqrt ((s/t)*(round n).real B)*Real.sqrt (s*(∫ x,‖gradS ψ x‖^2 ∂round n))
  rw [hGradInt]
  refine (mul_le_mul_of_nonneg_left hCut (by positivity)).trans_eq ?_
  let P := (round n).real B
  let E := ∫ x,‖gradS ψ x‖^2 ∂round n
  have hP : 0 ≤ P := ENNReal.toReal_nonneg
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hEq : s/Real.sqrt t*(Real.sqrt P*Real.sqrt E) =
      Real.sqrt (s/t*P)*Real.sqrt (s*E) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [mul_pow,mul_pow,mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hE,
      Real.sq_sqrt (mul_nonneg (div_nonneg hs.le ht.le) hP),Real.sq_sqrt (mul_nonneg hs.le hE),
      div_pow,Real.sq_sqrt ht.le]
    field_simp
  change (2*s*γ/Real.sqrt t)*(K*(Real.sqrt P*Real.sqrt E)) =
    (2*K*γ)*Real.sqrt (s/t*P)*Real.sqrt (s*E)
  calc
    _ = (2*K*γ)*(s/Real.sqrt t*(Real.sqrt P*Real.sqrt E)) := by ring
    _ = _ := by rw [hEq]; ring

end YauGap.Recovery
