module
public import Gap.Core.Mixed.Quantitative
public import Gap.Angular.ActualClippingMajorant

/-! # A scaled physical marker and its exact joint energy identity -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

/-- The scale here is the product of the fixed resolvent parameter and
the scale of the original charge. The residual is kept unscaled. -/
structure Marker (ρ : Amb n → ℝ) (s : ℝ) (F G : Amb n → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  source : ContDiff ℝ ∞ G
  eqn : Mixed.Charge ρ s F (G - F)

theorem exists_marker (hn : 0 < n) (h : SmoothPair ρ A)
    (hs : 0 < s) (hG : ContDiff ℝ ∞ G) : ∃ F, Marker ρ s F G := by
  obtain ⟨p⟩ := exists_roundDensityBounds h.1.continuous (fun x hx => (h.2.2.2 x hx).1)
  obtain ⟨v,hv⟩ := smooth_resolvent_exists hn h p hs ⟨G,hG⟩
  exact ⟨v.val,Limit.SmoothSphereTests.smooth v,hG,
    (Mixed.charge_iff h).mpr ((smooth_resolvent_iff hn h p hs v ⟨G,hG⟩).mp hv)⟩

theorem Marker.residual (hm : Marker ρ s F G) : ContDiff ℝ ∞ (G-F) :=
  hm.source.sub hm.smooth

def volE (f : Amb n → ℝ) : ℝ := ∫ x, ‖gradS f x‖^2 ∂round n
def tensE (U : Amb n → End n) : ℝ := ∫ x, hsSq (U x) ∂round n

theorem volE_nonneg (f : Amb n → ℝ) : 0 ≤ volE f := integral_nonneg fun _ => sq_nonneg _
theorem tensE_nonneg (U : Amb n → End n) : 0 ≤ tensE U := integral_nonneg fun _ => sq_nonneg _

theorem Marker.joint (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) :
    tensE (correctedTensor ρ A s F (G-F)) + normalDefect ρ A (G-F) +
      s * (energy (weighted ρ) A F + energy (weighted ρ) A (G-F) + s * volE F) =
      s * energy (weighted ρ) A G := by
  have he := energy_sum h hm.smooth hm.residual
  rw [add_sub_cancel] at he
  unfold tensE volE
  rw [corrected_square hn h hs hm.smooth hm.residual hm.eqn,
    chargeCovariance_eq_gradient hn h hm.smooth hm.residual hm.eqn,he]
  ring

theorem Marker.bounds (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hm : Marker ρ s F G) (hG : energy (weighted ρ) A G ≤ H) :
    energy (weighted ρ) A F ≤ H ∧ energy (weighted ρ) A (G-F) ≤ H ∧
    s * volE F ≤ H ∧
    tensE (correctedTensor ρ A s F (G-F)) + normalDefect ρ A (G-F) ≤ s * H := by
  have h0 := h.2.2.1.energy_nonneg F
  have h1 := h.2.2.1.energy_nonneg (G-F)
  have h2 := mul_nonneg hs.le (volE_nonneg F)
  have h3 := add_nonneg (tensE_nonneg (correctedTensor ρ A s F (G-F)))
    (normalDefect_nonneg hn h (G-F))
  have h4 := (hm.joint hn h hs).le.trans (mul_le_mul_of_nonneg_left hG hs.le)
  have h5 := le_of_mul_le_mul_left ((le_add_of_nonneg_left h3).trans h4) hs
  exact ⟨by linarith only [h5,h1,h2],by linarith only [h5,h0,h2],
    by linarith only [h5,h0,h1],(le_add_of_nonneg_right
      (mul_nonneg hs.le (add_nonneg (add_nonneg h0 h1) h2))).trans h4⟩

end YauGap.Transfer
