module
public import Gap.Core.Transfer.Projection
public import Gap.Core.Transfer.AngleHeat

/-! # Volume Dirichlet estimate from the two trace masses -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem potential_volume (hn : 0 < n) (hL : ContDiff ℝ ∞ L)
    (hM : 0 ≤ M) (hb : Bounded M L)
    (hf : Cost (round n) f K) (hp : Cost (round n) p K)
    (hf0 : ∀ᵐ x ∂round n, 0 ≤ f x) (hp0 : ∀ᵐ x ∂round n, 0 ≤ p x)
    (he : ∀ x, ‖x‖ = Real.sqrt n → f x - p x = -s * lapS L x) :
    s*volE L ≤ M*(K+K) := by
  have h1 : volE L = -(∫ x, L x * lapS L x ∂round n) := by
    rw [← round_green hn hL hL]
    simp only [volE, real_inner_self_eq_norm_sq]
  rw [h1,mul_neg,← integral_const_mul,← integral_neg]
  apply ((hf.add hp).mul hM).upper
  · exact (isotropic_round_stress hn).integrable
      ((continuous_const.mul (hL.continuous.mul (Geometry.contDiff_lapS hL).continuous)).neg)
  filter_upwards [round_support n,hf0,hp0] with x hx hfx hpx
  rw [show -(s * (L x * lapS L x)) = L x * (f x-p x) by rw [he x hx];ring]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul (hb x hx)
      ((abs_sub _ _).trans (by rw [abs_of_nonneg hfx,abs_of_nonneg hpx]))
      (abs_nonneg _) hM)

theorem heat_density_pos (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ scalarRotationHeat hn t (ρ*w) x :=
  (norm_nonneg _).trans (heat_norm hn t h hw h0 hx)

theorem heat_volume (hn : 0 < n) (t : NNReal) (h : SmoothPair ρ A)
    (hw : ContDiff ℝ ∞ w) (h0 : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ w x)
    (hk : (∫ x, w x ∂weighted ρ) ≤ K)
    (hL : ContDiff ℝ ∞ L) (hM : 0 ≤ M) (hb : Bounded M L)
    (he : ∀ x, ‖x‖ = Real.sqrt n → ρ x*w x - scalarRotationHeat hn t (ρ*w) x = -s * lapS L x) :
    s*volE L ≤ M*(K+K) := by
  have h1 : Cost (round n) (ρ*w) K := by
    refine ⟨(isotropic_round_stress hn).integrable (h.1.continuous.mul hw.continuous),?_⟩
    exact (weighted_integral_eq_mul h _).ge.trans hk
  refine potential_volume hn hL hM hb h1 (scalar_cost hn t h1) ?_ ?_ he
  · filter_upwards [round_support n] with x hx
    exact mul_nonneg (h.2.2.2 x hx).1.le (h0 x hx)
  · filter_upwards [round_support n] with x hx
    exact heat_density_pos hn t h hw h0 hx

end YauGap.Transfer
