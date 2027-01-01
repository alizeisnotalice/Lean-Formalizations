module
public import Gap.Core.Transfer.Combined

/-! # Two-stress transfer for any positive source satisfying the primitive bounds -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

/-- Estimates on the original weight and its primitive. No condition depends on
the marked output. The projection and the angle are built from the same U. -/
structure Primitive (ρ : Amb n → ℝ) (A : Amb n → End n) (s M K : ℝ)
    (W L w p : Amb n → ℝ) (U : Amb n → End n) : Prop where
  smooth : ContDiff ℝ ∞ L
  weight : ContDiff ℝ ∞ w
  trace : ContDiff ℝ ∞ p
  tensor : IsRoundSymmetricTensor U
  tr : ∀ x, ‖x‖ = Real.sqrt n → LinearMap.trace ℝ (Amb n) (U x).toLinearMap = p x
  lap : ∀ x, ‖x‖ = Real.sqrt n → ρ x*w x - p x = -s * lapS L x
  nonneg : ∀ᵐ x ∂weighted ρ, 0 ≤ W x
  pos : ∀ᵐ x ∂weighted ρ, 0 ≤ angle A U p x
  bounded : Bounded M L
  mass : Bounded M w
  energy : YauGap.energy (weighted ρ) A w ≤ K
  volume : s*volE L ≤ K
  defect : tensE (localTensor ρ A U s L w) + normalDefect ρ A w ≤ s*K
  traceBound : Cost (weighted ρ) (fun x => W x*e A L x) K
  angleBound : Cost (weighted ρ) (fun x => W x*angle A U p x) (s*K)
  variation : ∃ J, Fisher (projected U p) J ∧ Cost (round n) J K

set_option maxHeartbeats 1000000 in
theorem projection_angle (hn : 0 < n) (h : SmoothPair ρ A) (hs : 0 < s)
    (hM : 0 ≤ M) (hP : Primitive ρ A s M K W L w p U) (hm : Marker ρ s F G)
    (hG : Bounded M G) (hg : Supported W M G)
    (hW : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hu : energy (weighted ρ) A G ≤ H) :
    projection U p F + s⁻¹ * normalAngle ρ A U p F ≤ factor M*(K+H) := by
  have hF : Bounded M F := hm.abs_le hn h hs hG
  have hK := (h.2.2.1.energy_nonneg w).trans hP.energy
  have hH := (h.2.2.1.energy_nonneg G).trans hu
  obtain ⟨hf,hb,hv,hz⟩ := hm.bounds hn h hs hu
  obtain ⟨J,hJ,hc⟩ := hP.variation
  have he := round_twoStress hn s hs h hP.tensor hm.smooth hP.smooth hm.residual hP.weight
    hP.trace hP.tr hm.eqn hP.lap
  dsimp only at he
  have ht := tensor_skew hn
    (cont_corr (s := s) h hm.smooth hm.residual)
    (cont_localTensor (s := s) h hP.tensor hP.smooth hP.weight) hF hP.bounded
  have hg' := gradient_skew hn hm.smooth hP.smooth hF hP.bounded
  have hd := projection_absorb hn h hM hP.tensor hP.trace hP.weight hm.smooth hF hP.mass
    hJ hc hP.energy hf
  refine combine hs hM hK hH he ht (normal_skew hn h hP.weight hm.residual hF hP.bounded)
    hP.defect hz ?_ (angle_absorb h hM hP.tensor hP.trace hm hW hP.pos hP.angleBound)
    hd (intrinsic_cross h hM hm hP.smooth hP.nonneg hg hF hG hP.bounded hP.traceBound hf hu hb)
  apply (mul_le_mul_of_nonneg_left hg' hs.le).trans
  rw [mul_left_comm s, mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hP.volume hv) (by positivity)

end YauGap.Transfer
