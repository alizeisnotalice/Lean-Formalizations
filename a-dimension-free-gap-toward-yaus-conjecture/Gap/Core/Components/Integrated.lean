module
public import Gap.Core.Components.Measurable

/-! # Log-time integral of the scaled first energy -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem energy_nonneg {r : ℝ} (hr : 0 ≤ r) (f : Amb n → ℝ) : 0 ≤ scalarFirstEnergy r f :=
  integral_nonneg fun _ => add_nonneg (mul_nonneg (inv_nonneg.mpr hr) (sq_nonneg _)) (sq_nonneg _)

theorem summed_H1 (hn : 0 < n) {h T : ℝ} (hh : 0 < h)
    {F : ℝ → Amb n → ℝ} (hF : ∀ r, ContDiff ℝ ∞ (F r))
    (hm : Measurable (Function.uncurry F)) {N : ℝ → ℝ}
    (hN : Integrable (fun r => (N r)^2) (volume.restrict {r | Real.exp r ≤ T}))
    (hD : ∀ r, Real.exp r ≤ T → 0 ≤ N r ∧ DualBound (h*Real.exp r) (F r) (N r)) :
    let τ := volume.restrict {r | Real.exp r ≤ T}
    let L r := h*Real.exp r
    let U r := primitive hn (L r) (F r)
    Integrable (fun r => scalarFirstEnergy (L r) (U r)) τ ∧
    (∫ r, scalarFirstEnergy (L r) (U r) ∂τ) ≤ 9 * ∫ r, (N r)^2 ∂τ := by
  intro τ L U
  have hL : Measurable L := measurable_const.mul Real.measurable_exp
  have hL₀ (r : ℝ) : 0 < L r := mul_pos hh (Real.exp_pos r)
  have hU : Measurable (Function.uncurry U) := primitive_measurable hn hL (fun r => (hL₀ r).le) hm
  have hu (r : ℝ) : ContDiff ℝ ∞ (U r) := primitive_smooth hn (hL₀ r).le (hF r)
  have hQ : Measurable (fun r => scalarFirstEnergy (L r) (U r)) :=
    energy_measurable hL hU hu
  have hA : ∀ᵐ r ∂τ, Real.exp r ≤ T :=
    ae_restrict_mem (measurableSet_le Real.measurable_exp measurable_const)
  have hp : ∀ᵐ r ∂τ, scalarFirstEnergy (L r) (U r) ≤ 9*(N r)^2 := by
    filter_upwards [hA] with r hr
    have he := primitive_H1 hn (hL₀ r).le (hL₀ r) (hF r) (hD r hr).1 (hD r hr).2
    rw [div_self (hL₀ r).ne'] at he
    have he₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
    rw [Real.sq_sqrt (energy_nonneg (hL₀ r).le _)] at he₂
    exact he₂.trans_eq (by ring)
  have hi : Integrable (fun r => scalarFirstEnergy (L r) (U r)) τ :=
    (hN.const_mul 9).mono' hQ.aestronglyMeasurable
      (by filter_upwards [hp] with r hr; rwa [Real.norm_of_nonneg (energy_nonneg (hL₀ r).le _)])
  exact ⟨hi,(integral_mono_ae hi (hN.const_mul 9) hp).trans_eq (integral_const_mul _ _)⟩

end YauGap.Components
