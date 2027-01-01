module
public import Gap.Core.Components.Heat
public import Gap.Angular.RotationScalarHeat
public import Gap.Core.Transport.Vector

/-! # The physical formula for each Borel primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem heat_eq (hn : 0 < n) (h : SmoothPair ρ A) {t : ℝ} (ht : 0 < t)
    (hg : Measurable g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    scalarRotationHeat hn t.toNNReal (ρ*g) x =
      ∫ y,kernel n t x y • g y ∂weighted ρ := by
  have he := Heat.roundRotationHeat_integral_scalar hn ht hx
    (f := ρ*g) (h.1.continuous.measurable.mul hg).aestronglyMeasurable
  have hRot (a : TensorRotationGroup n) :
      ((roundRotationHeatLaw n hn).rotation a) x = (a : End n) x := rfl
  simp_rw [hRot] at he
  rw [weighted_integral_eq_mul h]
  apply he.trans
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.mul_apply,smul_eq_mul]
  ring

theorem primitive_eq (hn : 0 < n) (h : SmoothPair ρ A) {L : ℝ} (hL : 0 ≤ L)
    (hg : Measurable g) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    primitive hn L (ρ*g) x = Transport.integrateHeat L (weighted ρ) g x := by
  rw [primitive, intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := 0) (b := L))] with l hl
  exact heat_eq hn h hl.1 hg hx

end YauGap.Components
