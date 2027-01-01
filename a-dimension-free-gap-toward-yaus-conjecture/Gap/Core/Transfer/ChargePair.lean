module
public import Gap.Core.Transfer.AnglePair
public import Gap.Core.Transfer.InstantEstimate
public import Gap.Angular.ActualAngularEnergy

/-! # Angular integrals for the predecessor energy and transferred normal term -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem heatNormal_eq (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    (hF : Measurable F) (hF0 : Bounded H F) (hw : Measurable w) (hb : Bounded M w) :
    heatNormal hn l ρ A w F =
      RoundNormal.angularI n hn ρ A l ((fun x => F x ^ 2) ∘ radial n) (w ∘ radial n) := by
  apply heatAngle_pair hn h hl (hF.pow_const 2) (H := H^2) _ hw hb
  intro x hx
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hF0 x hx) 2

theorem charge_pair (hn : 0 < n) (h : SmoothPair ρ A) {l : ℝ} (hl : 0 < l)
    (hw : ContDiff ℝ ∞ w) :
    chargeAngularAt hn l.toNNReal ρ A w =
      RoundNormal.angularI n hn ρ A l (w ∘ radial n) (w ∘ radial n) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt (n:ℝ))).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  have hb : Bounded C w := fun x hx => by
    rw [← Real.norm_eq_abs]
    exact hC x (mem_sphere_zero_iff_norm.mpr hx)
  rw [← heatAngle_pair hn h hl hw.continuous.measurable hb hw.continuous.measurable hb,
    weighted_integral_eq_mul h]
  let p := scalarRotationHeat hn l.toNNReal (ρ*w)
  let T := roundChargeTensor ρ A w
  let U := tensorRotationHeat hn l.toNNReal T
  have hp : Continuous p := (scalarRotationHeat_contDiff hn l.toNNReal (h.1.mul hw)).continuous
  have hT : Continuous T := (normal_symmetric hn h hw).smooth.continuous
  have hU : Continuous U := (tensorRotationHeat_contDiff hn _ (normal_symmetric hn h hw).smooth).continuous
  have hω := isotropic_round_stress hn
  have h1 : Integrable (fun x => ρ x*w x*p x) (round n) := hω.integrable ((h.1.continuous.mul hw.continuous).mul hp)
  have h2 := hω.integrable (continuous_tensorPair hT hU)
  change (∫ x, ρ x*w x*p x ∂round n) -
    (∫ x, ⟪Geometry.tensorCoordinates (T x), Geometry.tensorCoordinates (U x)⟫_ℝ ∂round n) = _
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change ρ x*w x*p x - ⟪Geometry.tensorCoordinates ((ρ x*w x) • complement A x),
    Geometry.tensorCoordinates (U x)⟫_ℝ = ρ x*(w x*(p x -
    ⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ))
  rw [map_smul,real_inner_smul_left]
  ring

theorem projection_angularI_at {hn : 0 < n} {h : SmoothPair ρ A} {hw : ContDiff ℝ ∞ w}
    {hs : 0 < s} {l : ℝ} {hl : 0 < l} (hc : ChargeAt hn h hw hs hl W M K)
    (hM : 0 ≤ M) (hW : ∀ᵐ x ∂weighted ρ, 0 ≤ W x)
    (hm : Marker ρ s F G) (hG : Bounded M G) (hg : Supported W M G)
    (hGW : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hu : energy (weighted ρ) A G ≤ H) :
    heatProjection hn l ρ A w F + s⁻¹ *
      RoundNormal.angularI n hn ρ A l ((fun x => F x ^ 2) ∘ radial n) (w ∘ radial n) ≤
      factor M*((1+2*M)*K+H) := by
  rw [← heatNormal_eq hn h hl hm.smooth.continuous.measurable (hm.abs_le hn h hs hG)
    hw.continuous.measurable hc.bounded]
  exact projection_at hc hM hW hm hG hg hGW hu

end YauGap.Transfer
