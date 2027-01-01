module
public import Gap.Core.Transfer.Volume
public import Gap.Core.Transfer.Costs

/-! # Absorption of half of the normal angle at the unrestricted end -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

def angle (A U : Amb n → End n) (p : Amb n → ℝ) (x : Amb n) :=
  p x - ⟪Geometry.tensorCoordinates (complement A x),Geometry.tensorCoordinates (U x)⟫_ℝ

def normalAngle (ρ : Amb n → ℝ) (A U : Amb n → End n) (p F : Amb n → ℝ) :=
  ∫ x, (F x)^2 * angle A U p x ∂weighted ρ

theorem angle_cont (h : SmoothPair ρ A) (hU : IsRoundSymmetricTensor U)
    (hp : ContDiff ℝ ∞ p) : Continuous (angle A U p) := by
  have ht := (Geometry.tensorCoordinates (n := n)).continuous_of_finiteDimensional
  exact hp.continuous.sub ((ht.comp (contDiff_proj.continuous.sub h.2.1.continuous)).inner
    (ht.comp hU.smooth.continuous))

theorem angle_nonneg (hA : ∀ᵐ x ∂weighted ρ, 0 ≤ angle A U p x) (F : Amb n → ℝ) :
    0 ≤ normalAngle ρ A U p F :=
  integral_nonneg_of_ae (hA.mono fun _ hx => mul_nonneg (sq_nonneg _) hx)

theorem angle_absorb (h : SmoothPair ρ A) (hM : 0 ≤ M)
    (hU : IsRoundSymmetricTensor U) (hp : ContDiff ℝ ∞ p) (hm : Marker ρ s F G)
    (hG : ∀ᵐ x ∂weighted ρ, (G x)^2 ≤ M*W x)
    (hA : ∀ᵐ x ∂weighted ρ, 0 ≤ angle A U p x)
    (hc : Cost (weighted ρ) (fun x => W x*angle A U p x) (s*K)) :
    (∫ x, F x * (G-F) x * angle A U p x ∂weighted ρ) +
      1/2 * normalAngle ρ A U p F ≤ M/2 * (s*K) := by
  have hσ := h.2.2.1
  have ha := angle_cont h hU hp
  apply (hc.mul (by positivity : 0 ≤ M/2)).absorb
    (hσ.integrable ((hm.smooth.continuous.mul hm.residual.continuous).mul ha))
    (hσ.integrable ((hm.smooth.continuous.pow 2).mul ha))
  filter_upwards [hG,hA] with x hg hx
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_right hg hx,mul_nonneg (sq_nonneg (G x-F x)) hx]

end YauGap.Transfer
