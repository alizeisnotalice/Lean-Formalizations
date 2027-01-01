module
public import Gap.Core.Transfer.Projection

/-! # Testing the physical resolvent against a quadratic multiplier -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transfer
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem grad_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradS (f*g) = fun x => f x • gradS g x + g x • gradS f x := by
  funext x
  unfold gradS gradient
  change proj x ((InnerProductSpace.toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => f y*g y) x)) =
    f x • proj x ((InnerProductSpace.toDual ℝ (Amb n)).symm (fderiv ℝ g x)) +
      g x • proj x ((InnerProductSpace.toDual ℝ (Amb n)).symm (fderiv ℝ f x))
  rw [fderiv_fun_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, map_smul, map_smul, map_add, map_smul, map_smul]

theorem Marker.green (hn : 0 < n) (h : SmoothPair ρ A) (hm : Marker ρ s F G)
    (hu : ContDiff ℝ ∞ u) :
    (∫ x, (G x-F x)*u x ∂weighted ρ) =
      s * ∫ x, ⟪gradS F x,gradS u x⟫_ℝ ∂round n := by
  rw [weighted_integral_eq_mul h,round_green hn hm.smooth hu,mul_neg,← neg_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  have he := hm.eqn x hx
  rw [Pi.sub_apply] at he
  rw [← mul_assoc,he]
  ring

theorem test_lower (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ u)
    (x : Amb n) (hx : |F x| ≤ M) :
    ‖gradS F x‖^2 * (u x)^2 ≤
      2*⟪gradS F x,gradS (F*(u*u)) x⟫_ℝ + 4*M^2*‖gradS u x‖^2 := by
  rw [grad_mul (g := u*u) hF (hu.mul hu),grad_mul hu hu]
  simp only [Pi.mul_apply,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have he := sq_nonneg ‖u x • gradS F x + (2*F x) • gradS u x‖
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at he
  have h2 : (F x)^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith only [he,mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖gradS u x‖)]

end YauGap.Transfer
