module

public import Gap.Geometry.WeakLocalCurrentCost
public import Gap.Angular.LocalHeatCorrection
public import Gap.Selection.PotentialPairing

/-! # The actual rank-one negative cost in (M.10) -/

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace YauGap.Recovery YauGap.Moving YauGap.Heat
open scoped ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ W g : Amb n → ℝ} {A : Amb n → End n}

def localChargeFisher (A : Amb n → End n) (g W : Amb n → ℝ) (x : Amb n) : ℝ :=
  ⟪A x (gradS g x),gradS g x⟫_ℝ / W x

set_option maxHeartbeats 850000 in
theorem local_current_source_dual (hn : 0 < n) (pair : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hp : ∀ x, 0 ≤ W x)
    (hg : ContDiff ℝ ∞ g)
    (hRB : ∀ᵐ x ∂weighted ρ, x ∉ B → A x (gradS g x) = 0)
    (hR₀ : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → A x (gradS g x) = 0)
    (hBudget : Integrable (localChargeFisher A g W) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    RankOne.DualBound (h*t) (chargeGradientSource ρ A g)
      (Real.sqrt (localTraceConstant*D*s*h^(49/100 : ℝ)*
        (∫ x, localChargeFisher A g W x ∂weighted ρ))) := by
  exact local_weak_current_source_dual hn pair hB hW hp (contDiff_gradS hg).continuous.measurable
    hRB hR₀ hBudget hMass hD hs ht hh hh₁ hDensity

end YauGap.Geometry
