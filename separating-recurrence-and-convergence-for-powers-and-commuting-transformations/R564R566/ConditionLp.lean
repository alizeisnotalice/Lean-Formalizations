module
public import R564R566.UniformConditioning
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {A Ω:Type*} [Fintype A] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {p:ℕ} [Fact p.Prime]

theorem conditionDiff_memLp (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ)
    (hψ:∀a,Measurable (ψ a)) (hB:∀a x,‖ψ a x‖≤1) (hm:0 < labelRestricted w ℓ b (fun _=>1)) :
    MemLp (conditionDiff w ℓ b ψ) 2 μ :=
  MemLp.of_bound (conditionDiff_measurable w ℓ b ψ hψ).aestronglyMeasurable 2
    (ae_of_all μ (conditionDiff_norm_le_two w ℓ b ψ hB hm))

theorem conditionDiff_lpNorm_eq (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ) (hψ:∀a,Measurable (ψ a)) :
    lpNorm (conditionDiff w ℓ b ψ) 2 μ=Real.sqrt (∫x,‖conditionDiff w ℓ b ψ x‖^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (conditionDiff_measurable w ℓ b ψ hψ).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.sqrt_eq_rpow,one_div]

end PTZ.R564R566
