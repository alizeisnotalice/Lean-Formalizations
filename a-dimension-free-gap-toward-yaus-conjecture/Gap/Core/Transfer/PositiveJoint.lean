module
public import Gap.Core.Transfer.JointDensity

/-! # Positivity of all four costs before time integration -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Heat
variable {l : ℝ}

theorem normalCost_nonneg (hn : 0 < n) (h : SmoothPair ρ A) (hl : 0 < l)
    (hw : Continuous w) (h₀ : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ w y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) : 0 ≤ normalCost n l ρ A w x := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let z : {u : Amb n // ‖u‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨h0,hp,hν,hB⟩ := hN z
  rw [← normal_cost_average hn hl h hw _ _ hp hB]
  refine Finset.sum_nonneg fun i _ => mul_nonneg (h0 i) ?_
  apply integral_nonneg_of_ae
  filter_upwards [h.2.2.1.2.1] with y hy
  have he := norm_sphereBivector hn hx (hν i).1 (hν i).2
  exact mul_nonneg (mul_nonneg (kernel_positive hn hl hx hy).le (h₀ y hy))
    (projectedLineGap_and_normal_CS hn h hy he 0).1

theorem wedgeDensity_nonneg (hn : 0 < n) (h : SmoothPair ρ A) (hl : 0 < l)
    (h₀ : ∀ y, ‖y‖ = Real.sqrt n → 0 ≤ w y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (a : Amb n) :
    0 ≤ wedgeDensity n l ρ A w x a := by
  apply integral_nonneg_of_ae
  filter_upwards [h.2.2.1.2.1] with y hy
  exact mul_nonneg (mul_nonneg (kernel_positive hn hl hx hy).le (h₀ y hy))
    (roundBivectorStressQuad_nonneg_le_norm hn h hy _).1

theorem jointDensity_nonneg {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K) :
    0 ≤ jointDensity hn ρ A s l w F := by
  refine add_nonneg (add_nonneg (heatProjection_nonneg hn l h hw hc.pos hc.fisher)
    (mul_nonneg (inv_nonneg.mpr hs.le)
      (add_nonneg (heatNormal_nonneg hn l h hw hc.pos) ?_))) ?_
  · apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1] with x hx
    exact mul_nonneg (sq_nonneg _) (normalCost_nonneg hn h hl hw.continuous hc.pos hx)
  · apply integral_nonneg_of_ae
    filter_upwards [round_support n] with x hx
    exact wedgeDensity_nonneg hn h hl hc.pos hx _

end YauGap.Transfer
