module

public import Gap.Recovery.WeakSingleTimeTrace
public import Gap.Recovery.PositiveRankThreeTrace
public import Gap.Recovery.PositiveTraceTensor

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The physical scalar trace applied to regularized length gives the
same constant for a metric test field, with an integrable heat source. -/
theorem round_positive_trace_integrable_field (hn : 0 < n) {F : Amb n → ℝ}
    (hF : Integrable F (round n)) (hF₀ : 0 ≤ᵐ[round n] F)
    {Y : Amb n → H} (hY : ContDiff ℝ ∞ Y)
    (energy : Amb n → ℝ) (hEnergy : Continuous energy)
    (hMajor : ∀ ε > 0, ∀ x, ‖x‖ = Real.sqrt n → ‖gradS (regularizedLength ε Y) x‖^2 ≤ energy x)
    {l B : ℝ} (hl : 0 < l) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n l F x ≤ ENNReal.ofReal B) :
    Integrable (fun x => F x*‖Y x‖^2) (round n) ∧
      (∫ x, F x*‖Y x‖^2 ∂round n) ≤
        B/(1-Real.exp (-1))*(∫ x,l⁻¹*‖Y x‖^2+energy x ∂round n) := by
  let μ := round n
  let q := B/(1-Real.exp (-1))
  let a := l⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hl.le
  have hq : 0 ≤ q := div_nonneg hB (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
  have hInt {y : Amb n → ℝ} (hy : Continuous y) : Integrable (fun x => F x*y x) μ := by
    have he := integrable_smul_of_continuousOn_compact_support
      (isCompact_sphere (0 : Amb n) (Real.sqrt n))
      ((round_support n).mono fun x hx => by simpa only [Metric.mem_sphere,dist_zero_right] using hx)
      hy.continuousOn hF
    simpa only [smul_eq_mul] using he
  have hBase : Integrable (fun x => a*‖Y x‖^2+energy x) μ :=
    (Smoothing.round_param n).integrable (((hY.continuous.norm.pow 2).const_mul a).add hEnergy)
  have hI := hInt (hY.continuous.norm.pow 2)
  refine ⟨hI,?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(q*a+1)
  have hε : 0 < ε := div_pos hδ (show 0 < q*a+1 by positivity)
  let y := regularizedLength ε Y
  have hy := regularizedLength_smooth hε hY
  have hLo : (∫ x,F x*‖Y x‖^2 ∂μ) ≤ ∫ x,F x*y x^2 ∂μ :=
    integral_mono_ae hI (hInt (hy.continuous.pow 2)) (hF₀.mono fun x hx => by
      change F x*‖Y x‖^2 ≤ F x*y x^2
      rw [show y x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hε.le) hx)
  have hUp : (∫ x,a*y x^2+‖gradS y x‖^2 ∂μ) ≤
      (∫ x,a*‖Y x‖^2+energy x ∂μ)+a*ε := by
    have hConst : (∫ _ : Amb n,a*ε ∂μ) = a*ε := by simp [μ]
    rw [← hConst,← integral_add hBase (integrable_const _)]
    refine integral_mono_ae ((Smoothing.round_param n).integrable
      (((hy.continuous.pow 2).const_mul a).add ((contDiff_gradS hy).continuous.norm.pow 2)))
      (hBase.add (integrable_const _)) ?_
    exact (round_support n).mono fun x hx => by
      have hG := hMajor ε hε x hx
      change a*y x^2+‖gradS y x‖^2 ≤ a*‖Y x‖^2+energy x+a*ε
      rw [show y x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      linarith only [hG]
  have hR := hLo.trans ((round_positive_trace_integrable hn hF hF₀ hy hl hB hHeat).trans
    (mul_le_mul_of_nonneg_left hUp hq))
  have hErr : q*a*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < q*a+1 by positivity)]
    nlinarith only [hδ]
  change _ ≤ q*((∫ x,a*‖Y x‖^2+energy x ∂μ)+a*ε) at hR
  change _ ≤ q*(∫ x,a*‖Y x‖^2+energy x ∂μ)+δ
  linarith only [hR,hErr]

end YauGap.Recovery
