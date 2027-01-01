module
public import Gap.Core.Components.Physical
public import Gap.Core.Components.Scale
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Absolute integrability of the values, even at zero time -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Recovery YauGap.Endpoint YauGap.Comparison

theorem time_id {T : ℝ} (hT : 0 < T) : Integrable (fun t => t) (logTime T) := by
  rw [time_integrable hT,show {r | Real.exp r ≤ T} = Iic (Real.log T) from
    Set.ext fun _ => (Real.le_log_iff_exp_le hT).symm]
  exact integrableOn_exp_Iic _

theorem mass_first (hf : ContDiff ℝ ∞ f) {L : ℝ} (hL : 0 < L) :
    (∫ x, ‖f x‖ ∂round n) ≤ scalarFirstEnergy L f + L := by
  have he : (∫ _x, L ∂round n) = L := by simp
  refine le_trans ?_ (congrArg (fun a => scalarFirstEnergy L f + a) he).le
  rw [scalarFirstEnergy,← integral_add (energy_integrable hf _) (integrable_const _)]
  apply integral_mono (round_integrable_of_continuous hf.continuous.norm)
    ((energy_integrable hf _).add (integrable_const _))
  intro x
  change ‖f x‖ ≤ L⁻¹ * f x^2 + ‖gradS f x‖^2 + L
  rw [Real.norm_eq_abs]
  have h₁ : |f x| ≤ L⁻¹ * f x^2 + L := by
    apply (mul_le_mul_iff_right₀ hL).mp
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]
    nlinarith only [sq_nonneg (|f x|-L),sq_abs (f x),mul_nonneg hL.le (abs_nonneg (f x))]
  linarith only [h₁,sq_nonneg ‖gradS f x‖]

theorem integrable_values {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    {U : ℝ → Amb n → ℝ} (hu : ∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (U t))
    (hm : Measurable (Function.uncurry U))
    (hI : Integrable (fun t => scalarFirstEnergy (r*t) (U t)) (logTime T)) :
    Integrable (Function.uncurry U) ((logTime T).prod (round n)) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨(ae_time T).mono fun t ht => round_integrable_of_continuous (hu t ht).continuous,?_⟩
  apply (hI.add ((time_id hT).const_mul r)).mono'
    (hm.stronglyMeasurable.norm.integral_prod_right' (ν := round n)).aestronglyMeasurable
  filter_upwards [ae_time T] with t ht
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact mass_first (hu t ht) (mul_pos hr ht.1)

end YauGap.Components
