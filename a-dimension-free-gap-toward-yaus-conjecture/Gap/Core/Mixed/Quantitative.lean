module
public import Gap.Core.Mixed.Control

/-! # The mixed derivative estimate with an absolute constant -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

theorem Charge.cov (hn : 0 < n) (h : SmoothPair ρ A) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hu : ContDiff ℝ ∞ u) (hab : Charge ρ s a b) :
    stressCovariance (weighted ρ) b u = s * mixedRoundPair a (gradS u) := by
  have hzero := chargeMean_zero hn h ha hab
  let m := ∫ x, u x ∂weighted ρ
  have hi : Integrable (fun x => b x * u x) (weighted ρ) :=
    h.2.2.1.integrable (hb.continuous.mul hu.continuous)
  have hj := (h.2.2.1.integrable hb.continuous).mul_const m
  rw [stressCovariance,hzero,mixedRoundPair,round_green hn ha hu]
  change (∫ x, (b x - 0) * (u x - m) ∂weighted ρ) = _
  simp only [sub_zero,mul_sub]
  rw [integral_sub hi hj,integral_mul_const,hzero,zero_mul,sub_zero,weighted_integral_eq_mul h]
  have heq : (fun x => ρ x * (b x * u x)) =ᵐ[round n]
      fun x => (-s) * (u x * lapS a x) := by
    filter_upwards [round_support n] with x hx
    rw [← mul_assoc,hab x hx]
    ring
  rw [integral_congr_ae heq,integral_const_mul]
  ring

theorem quantitative (hn : 2 ≤ n) (h : SmoothPair ρ A) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hab : Charge ρ s a b)
    (hα : ContDiff ℝ ∞ α) (ht : Tangent α) :
    |mixedStressPair (weighted ρ) A a α - (s/2) * mixedRoundPair a α| ≤
      5 * Real.sqrt (err ρ A a b) * J ρ A s α := by
  have hn' : 0 < n := by omega
  obtain ⟨u,η,hu,hη,he,hc⟩ := hodge hn' hα ht
  have hp : mixedStressPair (weighted ρ) A b (gradS u) =
      B ρ A b u + (s/2) * mixedRoundPair a (gradS u) := by
    rw [intrinsic_grad h,B,hab.cov hn' h ha hb hu]
    ring
  have hω := isotropic_round_stress hn'
  have hga := (contDiff_gradS ha).continuous
  have hgu := (contDiff_gradS hu).continuous
  have hge := hη.smooth.continuous
  rw [mixedDerivative_decompose he (hη.ortho hn' ha) hp
    (pair_integrable h hb hgu) (pair_integrable h hb hge)
    (hω.integrable (hga.inner hgu)) (hω.integrable (hga.inner hge)),pair_sub h ha hb hα.continuous]
  obtain ⟨_,_,h1,h2⟩ := err_bounds hn h ha hb
  have h3 := (stress_cs h (ha.sub hb) hα.continuous).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _))
  have h4 := (hη.pair_bound hn' h hs ha hb hab hc).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt h2) zero_le_two) (by positivity))
  have h5 := exact_control hn h hs ha hb hab hα hu hη he hc
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5).trans ?_)
  unfold J
  exact le_of_eq (by ring)

end YauGap.Mixed
