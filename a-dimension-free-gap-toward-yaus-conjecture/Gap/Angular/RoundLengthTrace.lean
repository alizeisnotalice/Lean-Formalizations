module

public import Gap.Angular.RankThreeLength

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public section

namespace YauGap.Geometry

open YauGap.Recovery YauGap.Moving YauGap.Selection

variable {n : ℕ}

/-- A scalar spherical trace also controls the squared length of a smooth
Hilbert-valued field whenever its regularized lengths have controlled
tangential derivative energy. -/
theorem round_length_trace_of_scalar (μ : Measure (Amb n)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n) {t D : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hScalar : ∀ {f : Amb n → ℝ}, ContDiff ℝ ∞ f →
      (∫ x,f x^2 ∂μ) ≤ D*(∫ x,t⁻¹*f x^2+‖gradS f x‖^2 ∂round n))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V : Amb n → F} (hV : ContDiff ℝ ∞ V) {J : Amb n → ℝ} (hJ : Continuous J)
    (hMajor : ∀ a > 0, ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (regularizedLength a V) x‖^2 ≤ J x) :
    (∫ x,‖V x‖^2 ∂μ) ≤ D*(∫ x,t⁻¹*‖V x‖^2+J x ∂round n) := by
  let E x := t⁻¹*‖V x‖^2+J x
  have hE : Integrable E (round n) :=
    round_integrable_of_continuous (((hV.continuous.norm.pow 2).const_mul _).add hJ)
  apply le_of_forall_pos_le_add
  intro δ hδ
  let a := δ/(D*t⁻¹+1)
  have ha : 0 < a := div_pos hδ (by positivity)
  let V' := regularizedLength a V
  have hV' : ContDiff ℝ ∞ V' := regularizedLength_smooth ha hV
  have hLo : (∫ x,‖V x‖^2 ∂μ) ≤ ∫ x,(V' x)^2 ∂μ := by
    apply integral_mono
      ((memLp_roundSupport hμ (hV.continuous.norm.pow 2)).integrable (by norm_num))
      ((memLp_roundSupport hμ (hV'.continuous.pow 2)).integrable (by norm_num))
    intro x
    change ‖V x‖^2 ≤ (V' x)^2
    rw [show (V' x)^2 = ‖V x‖^2+a from regularizedLength_sq ha.le V x]
    exact le_add_of_nonneg_right ha.le
  have hUp : (∫ x,t⁻¹*(V' x)^2+‖gradS V' x‖^2 ∂round n) ≤ (∫ x,E x ∂round n)+t⁻¹*a := by
    rw [← show (∫ _ : Amb n, t⁻¹*a ∂round n) = t⁻¹*a by simp,← integral_add hE (integrable_const _)]
    apply integral_mono_ae
      (round_integrable_of_continuous (((hV'.continuous.pow 2).const_mul _).add ((contDiff_gradS hV').continuous.norm.pow 2)))
      (hE.add (integrable_const _))
    filter_upwards [round_support n] with x hx
    have hlocal := hMajor a ha x hx
    change t⁻¹*(V' x)^2+‖gradS V' x‖^2 ≤ E x+t⁻¹*a
    rw [show (V' x)^2 = ‖V x‖^2+a from regularizedLength_sq ha.le V x]
    exact (add_le_add_right hlocal _).trans_eq (by unfold E; ring)
  have hTrace := hScalar hV'
  have hA : D*(t⁻¹*a) ≤ δ := by
    unfold a
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (show 0 < D*t⁻¹+1 by positivity)]
    nlinarith only [hδ]
  have h := hLo.trans (hTrace.trans (mul_le_mul_of_nonneg_left hUp hD))
  change (∫ x, ‖V x‖^2 ∂μ) ≤ D*((∫ x,E x ∂round n)+t⁻¹*a) at h
  change (∫ x, ‖V x‖^2 ∂μ) ≤ D*(∫ x,E x ∂round n)+δ
  linarith only [h,hA]

end YauGap.Geometry
