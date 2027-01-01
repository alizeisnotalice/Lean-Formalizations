module
public import Gap.Core.Components.Integrated

/-! # Shortening the time endpoint without increasing the dual cost -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem energy_integrable (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    Integrable (fun x => t⁻¹*f x^2 + ‖gradS f x‖^2) (round n) :=
  Recovery.round_integrable_of_continuous
    (((hf.continuous.pow 2).const_mul _).add ((contDiff_gradS hf).continuous.norm.pow 2))

theorem energy_mono (hf : ContDiff ℝ ∞ f) {L t : ℝ} (hL : 0 < L) (hlt : L ≤ t) :
    scalarFirstEnergy t f ≤ scalarFirstEnergy L f := by
  apply integral_mono (energy_integrable hf _) (energy_integrable hf _)
  intro x
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (inv_anti₀ hL hlt) (sq_nonneg _)) _

theorem DualBound.shorten {L t N : ℝ} (hL : 0 < L) (hlt : L ≤ t) (hN : 0 ≤ N) (h : DualBound t f N) :
    DualBound L f N := fun Y hY =>
  (h Y hY).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (energy_mono hY hL hlt)) hN)

end YauGap.Components
