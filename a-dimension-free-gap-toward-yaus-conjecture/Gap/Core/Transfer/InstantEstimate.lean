module
public import Gap.Core.Transfer.Instant
public import Gap.Core.Transfer.Green

/-! # One-time projection with the five source estimates and explicit constants -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {l : ℝ}

/-- At a positive time, the heat estimates needed before log-time integration.
The right side depends on the charge and the common envelope, never on the marker. -/
structure ChargeAt (hn : 0 < n) (h : SmoothPair ρ A) (hw : ContDiff ℝ ∞ w)
    (hs : 0 < s) (hl : 0 < l) (W : Amb n → ℝ) (M K : ℝ) : Prop where
  pos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x
  bounded : Bounded M w
  primitive : Bounded M (primitiveAt hn (h.1.mul hw) hs hl)
  mass : (∫ x, w x ∂weighted ρ) ≤ K
  fisher : Cost (weighted ρ) (fisherDensity A w) K
  tensors : tensE (localTensor ρ A (tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A w))
      s (primitiveAt hn (h.1.mul hw) hs hl) w) + normalDefect ρ A w ≤ s*K
  trace : Cost (weighted ρ) (fun x => W x*e A (primitiveAt hn (h.1.mul hw) hs hl) x) K
  normal : Cost (weighted ρ) (fun x => W x*heatAngle hn l ρ A w x) (s*K)

theorem ChargeAt.nonneg {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K) : 0 ≤ K := by
  refine le_trans (integral_nonneg_of_ae ?_) hc.mass
  filter_upwards [h.2.2.1.2.1] with x hx
  exact hc.pos x hx

theorem Cost.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ}
    (ha : Cost μ a K) (hk : K ≤ H) : Cost μ a H :=
  ⟨ha.int,ha.le.trans hk⟩

theorem ChargeAt.input {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x) :
    Primitive ρ A s M ((1+2*M)*K) W (primitiveAt hn (h.1.mul hw) hs hl) w
      (scalarRotationHeat hn l.toNNReal (ρ*w))
      (tensorRotationHeat hn l.toNNReal (roundChargeTensor ρ A w)) := by
  have hh := smooth_primitiveAt hn (h.1.mul hw) hs hl
  have he := fun (x : Amb n) (hx : ‖x‖ = Real.sqrt n) =>
    primitiveAt_lap hn (h.1.mul hw) hs hl hx
  have hK : 0 ≤ K := hc.nonneg
  have h1 : K ≤ (1+2*M)*K := by nlinarith only [mul_nonneg hM hK]
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  refine ⟨hh,hw,scalarRotationHeat_contDiff hn _ (h.1.mul hw),
    heat_symmetric hn _ (normal_symmetric hn h hw),heat_trace hn _ h hw,he,hW,?_,
    hc.primitive,hc.bounded,?_,?_,hc.tensors.trans h2,hc.trace.mono h1,hc.normal.mono h2,?_⟩
  · filter_upwards [h.2.2.1.2.1] with x hx
    exact heat_angle_pos hn _ h hw hc.pos hx
  · exact (fisher_energy hn h hw hc.pos hc.bounded hM hc.fisher).trans
      (mul_le_mul_of_nonneg_right (by linarith) hK)
  · exact (heat_volume hn _ h hw hc.pos hc.mass hh hM hc.primitive he).trans (by linarith)
  · rw [projected_eq_heat hn _ h hw]
    have hF := fisher_heat hn l.toNNReal h hw hc.pos hc.fisher
    exact ⟨_,hF.1,hF.2.mono h1⟩

theorem projection_at {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x)
    (hm : Marker ρ s F G) (hG : Bounded M G) (hg : Supported W M G)
    (hGW : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hu : energy (weighted ρ) A G ≤ H) :
    heatProjection hn l ρ A w F + s⁻¹ * heatNormal hn l ρ A w F ≤
      factor M*((1+2*M)*K+H) := by
  have hh := projection_angle hn h hs hM (hc.input hM hW) hm hG hg hGW hu
  rw [projection,projected_eq_heat hn _ h hw] at hh
  exact hh

end YauGap.Transfer
