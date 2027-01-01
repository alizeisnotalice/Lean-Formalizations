module
public import Gap.Core.RankOne.Summed

/-! # The first integral in the vector primitive estimate -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Recovery

theorem hOne_sq {U : Amb n → Amb n} {t : ℝ} (ht : 0 < t) :
    hOne t U ^ 2 = (∫ x, hsSq (covD U x) ∂round n) + t⁻¹ * ∫ x, ‖U x‖^2 ∂round n := by
  unfold hOne
  exact Real.sq_sqrt (add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (inv_nonneg.mpr ht.le) (integral_nonneg fun _ => sq_nonneg _)))

theorem summed_H1 (hn : 0 < n) {h T : ℝ} (hh : 0 < h)
    {F : ℝ → Amb n → Amb n} (hF : ∀ r, ContDiff ℝ ∞ (F r)) (htan : ∀ r, Tangent (F r))
    (hm : Measurable (Function.uncurry F)) {N : ℝ → ℝ}
    (hN : Integrable (fun r => (N r)^2) (volume.restrict {r | Real.exp r ≤ T}))
    (hD : ∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (h*Real.exp r) (F r) (N r)) :
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let U r := primitive hn (L r) (F r)
    Integrable (fun r => hOne (L r) (U r)^2) τ ∧
    (∫ r, hOne (L r) (U r)^2 ∂τ) ≤ 36 * ∫ r, (N r)^2 ∂τ ∧
    (∀ᵐ r ∂τ, (∫ x, hsSq (covD (U r) x) ∂round n) ≤ 36 * (N r)^2) := by
  intro τ L U
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos r)
  have hU : Measurable (Function.uncurry U) := primitive_measurable hn hL (fun r => (hL₀ r).le) hm
  have hu (r : ℝ) : ContDiff ℝ ∞ (U r) := primitive_smooth hn (hL₀ r).le (hF r)
  have hQ : Measurable (fun r => hOne (L r) (U r)^2) :=
    (hOne_measurable hU hu hL).pow_const (2:ℕ)
  have hA : ∀ᵐ r ∂τ, Real.exp r ≤ T :=
    ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hp : ∀ᵐ r ∂τ, hOne (L r) (U r)^2 ≤ 36*(N r)^2 := by
    filter_upwards [hA] with r hr
    have he := primitive_H1 hn (hL₀ r).le (hL₀ r) (hD r hr).1 (hF r) (htan r) (hD r hr).2
    rw [div_self (hL₀ r).ne'] at he
    exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2).trans_eq (by ring)
  have hi : Integrable (fun r => hOne (L r) (U r)^2) τ :=
    (hN.const_mul 36).mono' hQ.aestronglyMeasurable
      (by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp)
  refine ⟨hi,(integral_mono_ae hi (hN.const_mul 36) hp).trans_eq (integral_const_mul _ _),?_⟩
  filter_upwards [hp] with r hr
  rw [hOne_sq (hL₀ r)] at hr
  exact (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hL₀ r).le)
    (integral_nonneg fun _ => sq_nonneg _))).trans hr

end YauGap.RankOne
