module

public import Gap.Recovery.RoundFisherRegularization
public import Gap.Recovery.ActualPositivePerturbation
public import Gap.Recovery.WeakNormalCurlApproximation

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem normalDefect_bounded_convergence {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) {V : Amb n → ℝ} {W : ℕ → Amb n → ℝ} {M : ℝ}
    (hW : ∀ j, AEStronglyMeasurable (W j) (round n))
    (hWb : ∀ j, ∀ᵐ x ∂round n, |W j x| ≤ M)
    (hPoint : ∀ᵐ x ∂round n, Tendsto (fun j => W j x) atTop (𝓝 (V x))) :
    Tendsto (fun j => normalDefect ρ A (W j)) atTop (𝓝 (normalDefect ρ A V)) := by
  let a := fun x => (ρ x)^2*(1-hsSq (complement A x))
  have ha : Continuous a := (h.1.continuous.pow 2).mul
    (continuous_const.sub (continuous_hsSq.comp (continuous_complement h.2.1.continuous)))
  obtain ⟨B,hB⟩ := norm_ae_bounded_round (round_support n) ha.continuousOn
  have hEq (U : Amb n → ℝ) : normalDefect ρ A U = ∫ x,a x*(U x)^2 ∂round n := by
    unfold normalDefect
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [a]; ring
  simp_rw [hEq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B*M^2)
  · exact Eventually.of_forall fun j => ha.aestronglyMeasurable.mul ((hW j).pow 2)
  · refine Eventually.of_forall fun j => ?_
    filter_upwards [hB,hWb j] with x hx hy
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hx (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2)
      (sq_nonneg _) ((norm_nonneg _).trans hx)
  · exact integrable_const _
  · exact hPoint.mono fun x hx => (hx.pow 2).const_mul (a x)

theorem paddedFisher_integrable {ρ V : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) {ε : ℝ} (hε : 0 < ε)
    (hV₀ : ∀ x, ‖x‖ = Real.sqrt n → ε ≤ V x) :
    Integrable (weakFisherDensity A V (gradS V)) (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let Y := gradS V
  have hY := (contDiff_gradS hV).continuous
  have hYL : MemLp Y 2 (weighted ρ) := memLp_roundSupport h.2.2.1.2.1 hY
  have hi : Integrable (fun x => ‖Y x‖^2) (weighted ρ) := hYL.integrable_norm_pow (by norm_num)
  have hMeas : AEStronglyMeasurable (weakFisherDensity A V Y) (weighted ρ) :=
    (((h.2.1.continuous.clm_apply hY).inner hY).measurable.div hV.continuous.measurable).aestronglyMeasurable
  apply (hi.const_mul ε⁻¹).mono' hMeas
  filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with x hx hA
  have hVT := hV₀ x hx
  have hVir : 0 < V x := hε.trans_le hVT
  have hN : ‖A x (Y x)‖ ≤ ‖Y x‖ :=
    ((A x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (Smoothing.admissible_norm_le hA))
  unfold weakFisherDensity
  rw [norm_div,Real.norm_of_nonneg hVir.le,div_eq_mul_inv,pow_two]
  exact (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)))
    ((inv_le_inv₀ hVir hε).2 hVT) (inv_nonneg.mpr hVir.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    |>.trans_eq (mul_comm _ _)

end YauGap.Recovery
