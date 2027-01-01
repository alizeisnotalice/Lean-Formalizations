module

public import Gap.Geometry.LocalChargeDualM16
public import Gap.Core.Components.Result

/-! # The same bound in the actual summed scalar-heat dual norm -/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace YauGap.Recovery YauGap.Heat
open scoped ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ W g : Amb n → ℝ} {A : Amb n → End n}

def localTraceConstant : ℝ := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2

theorem localTraceConstant_nonneg : 0 ≤ localTraceConstant := by
  unfold localTraceConstant
  positivity

theorem local_ratio_cost_nonneg (hW : ∀ x, 0 ≤ W x) :
    0 ≤ (∫ x, g x^2/W x ∂weighted ρ) := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hW x)

theorem local_scalar_source_dual (hn : 0 < n) (pair : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hg : Measurable g)
    (hW₀ : ∀ x, 0 ≤ W x)
    (hgB : ∀ᵐ x ∂weighted ρ, x ∉ B → g x = 0)
    (hg0 : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → g x = 0)
    (hBudget : Integrable (fun x => g x^2/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    Components.DualBound (h*t) (fun x => ρ x*g x)
      (Real.sqrt (localTraceConstant*D*s*h^(49/100 : ℝ)*(∫ x, g x^2/W x ∂weighted ρ))) := by
  let σ := centralDensityLaw (weighted ρ) W B
  let M := localTraceConstant*D*s*h^(49/100 : ℝ)
  let I := ∫ x, g x^2/W x ∂weighted ρ
  have hM : 0 ≤ M := by unfold M; positivity [localTraceConstant_nonneg]
  have hI : 0 ≤ I := local_ratio_cost_nonneg hW₀
  let : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  have hSupp : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae pair.2.2.1.2.1)
  intro Y hY
  have hE : 0 ≤ scalarFirstEnergy (h*t) Y := Components.energy_nonneg (mul_nonneg hh.le ht.le) Y
  have hT : (∫ x, Y x^2 ∂σ) ≤ M*scalarFirstEnergy (h*t) Y :=
    common_restricted_scalar_trace hn hSupp hY hD hs ht hh hh₁ hDensity
  change |∫ x, ρ x*g x*Y x ∂round n| ≤ Real.sqrt (M*I)*Real.sqrt (scalarFirstEnergy (h*t) Y)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg hM hI),Real.sq_sqrt hE]
  exact localized_scalar_charge_dual pair hB hW hg (ae_of_all _ hW₀) hgB hg0 hBudget hY hT hMass

end YauGap.Geometry
