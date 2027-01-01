module

public import Gap.Recovery.RoundTraceTest
public import Gap.Moving.DensityTransport
public import Gap.Geometry.TensorHeatInfinitesimal
public import Gap.Angular.LocalCaccioppoli

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def densityReciprocal {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) (x : Amb n) :=
  traceReciprocal p.lower (ρ x-p.lower)

theorem densityReciprocal_smooth {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ)
    (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (densityReciprocal p) :=
  (traceReciprocal_contDiff p.lower_pos).comp (hρ.sub contDiff_const)

theorem densityReciprocal_eq {ρ : Amb n → ℝ} (p : RoundDensityBounds ρ) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : densityReciprocal p x = (ρ x)⁻¹ := by
  unfold densityReciprocal
  rw [traceReciprocal_eq p.lower_pos (by linarith [p.lower_le x hx,p.lower_pos]),sub_add_cancel]

theorem densityReciprocal_grad_cancel (hn : 0 < n) {ρ : Amb n → ℝ}
    (p : RoundDensityBounds ρ) (hρ : ContDiff ℝ ∞ ρ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    densityReciprocal p x • gradS ρ x + ρ x • gradS (densityReciprocal p) x = 0 := by
  let R := densityReciprocal p
  have hR := densityReciprocal_smooth p hρ
  have he : ∀ y, ‖y‖ = Real.sqrt n → (ρ*R) y = (1:ℝ) := by
    intro y hy
    change ρ y*densityReciprocal p y = 1
    rw [densityReciprocal_eq p hy, mul_inv_cancel₀ ((p.lower_pos.trans_le (p.lower_le _ hy)).ne')]
  have hz := gradS_eqOn_round hn (hρ.mul hR) contDiff_const he hx
  change gradS (ρ*densityReciprocal p) x = gradS (fun _ => (1:ℝ)) x at hz
  rw [gradS_product_apply hρ hR] at hz
  simpa [gradS,gradient] using hz

end YauGap.Recovery
