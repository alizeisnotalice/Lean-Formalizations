module
public import Gap.Core.Transfer.Projection
public import Gap.Core.Transfer.AngleHeat
public import Gap.Recovery.ActualTraceDetection

/-! # Primitive and projection for the actual rotation heat at one time -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l : ℝ}

def primitiveAt (hn : 0 < n) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) : Amb n → ℝ :=
  (smooth_scaled_round_heat_primitive hn hf hs hl).choose

theorem smooth_primitiveAt (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) :
    ContDiff ℝ ∞ (primitiveAt hn hf hs hl) :=
  (smooth_scaled_round_heat_primitive hn hf hs hl).choose_spec.1

theorem primitiveAt_value (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    primitiveAt hn hf hs hl x = s⁻¹ * Endpoint.roundHeatPrimitive n l f x :=
  (smooth_scaled_round_heat_primitive hn hf hs hl).choose_spec.2.1 x hx

theorem primitiveAt_lap (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : 0 < s) (hl : 0 < l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    f x - scalarRotationHeat hn l.toNNReal f x = -s * lapS (primitiveAt hn hf hs hl) x := by
  rw [neg_mul,show s * lapS (primitiveAt hn hf hs hl) x = _
    from (smooth_scaled_round_heat_primitive hn hf hs hl).choose_spec.2.2 x hx,neg_sub]

def heatProjection (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w F : Amb n → ℝ) : ℝ :=
  ∫ x, e (tensorRotationHeat hn l.toNNReal (stressSource ρ A w)) F x ∂round n

def heatAngle (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w : Amb n → ℝ) : Amb n → ℝ :=
  angle A (tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A w))
    (scalarRotationHeat hn l.toNNReal (ρ*w))

def heatNormal (hn : 0 < n) (l : ℝ) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (w F : Amb n → ℝ) : ℝ :=
  ∫ x, (F x)^2 * heatAngle hn l ρ A w x ∂weighted ρ

theorem heatNormal_nonneg (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x) :
    0 ≤ heatNormal hn l ρ A w F := by
  apply integral_nonneg_of_ae
  filter_upwards [h.2.2.1.2.1] with x hx
  exact mul_nonneg (sq_nonneg _) (heat_angle_pos hn _ h hw h0 hx)

theorem heatProjection_nonneg (hn : 0 < n) (l : ℝ) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hc : Cost (weighted ρ) (fisherDensity A w) K) :
    0 ≤ heatProjection hn l ρ A w F := by
  apply integral_nonneg_of_ae
  filter_upwards [(fisher_heat hn l.toNNReal h hw h0 hc).1.positive] with x hx
  exact hx _

theorem fisher_energy (hn : 0 < n) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hb : Bounded M w) (hm : 0 ≤ M) (hc : Cost (weighted ρ) (fisherDensity A w) K) :
    energy (weighted ρ) A w ≤ M*K := by
  apply (Mixed.intrinsic_grad h w w).ge.trans
  apply (hc.mul hm).upper
  · exact h.2.2.1.integrable (cont_e h hw)
  filter_upwards [h.2.2.1.2.1] with x hx
  change e A w x ≤ M * (e A w x / w x)
  rcases (h0 x hx).eq_or_lt with hz|hp
  · simp [e,grad_zero hn hw h0 hx hz.symm]
  · have he : 0 ≤ e A w x := (h.2.2.2 x hx).2.1.2.2.1 _
    rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hb x hx)) he

end YauGap.Transfer
