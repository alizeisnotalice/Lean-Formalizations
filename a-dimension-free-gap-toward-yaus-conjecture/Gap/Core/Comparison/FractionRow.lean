module
public import Gap.Core.Comparison.Fraction
public import Gap.Endpoint.CommonRestrictedBandHeat

/-! # Small-fraction angle comparison at a fixed unrestricted endpoint -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open scoped ENNReal
variable {r t η : ℝ}

def mixedFactor (η H : ℝ) := 1536*(1+η⁻¹)*H

theorem fraction_error (hn : 0 < n) (h : SmoothPair ρ A) (hη : 0 < η)
    (hs : 0 < s) (hH : 0 ≤ H) (ht : 0 < t) (hr : r ∈ Ioc 0 1) (hf : Charge f)
    (d : Amb n → ℝ)
    (hb : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      heatApply (kernel n) l f y ≤ H*(s/t)*(t/l)^firstExponent*Real.exp (-((d y)^2/245760000)))
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    error hn η (r*t) A f x ≤ ENNReal.ofReal
      ((mixedFactor η H*s*r^gainExponent)*Real.exp (-(rate*(d x)^2))) := by
  obtain ⟨L,hL⟩ := hf.bdd
  have hp := mul_pos hr.1 ht
  have hrt := mul_le_of_le_one_left ht.le hr.2
  have hv : 0 ≤ H*(s/t) := by positivity
  have h1 (y : Amb n) (hy : ‖y‖ = Real.sqrt n) := at_half hr.1 ht hv
    (hb (r*t/2) ⟨half_pos hp,(half_le_self hp.le).trans hrt⟩ y hy)
  have h2 := at_full hr.1 ht hv (hb (r*t) ⟨hp,hrt⟩ x hx)
  have hQ : 0 ≤ 2*(H*(s/t))*r^(-firstExponent) := by have := hr.1; positivity
  have hi := row_replace hn h hη hp hf.meas hL hf.pos hQ (Real.exp_nonneg _) h1 hx h2
  apply ENNReal.ofReal_le_ofReal
  apply (sub_le_iff_le_add'.mpr hi).trans_eq
  rw [← (fraction_eq hr.1 ht).2.2]
  unfold mixedFactor
  field_simp
  ring

end YauGap.Comparison
