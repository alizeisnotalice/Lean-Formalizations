module
public import Gap.Core.Components.Heat
public import Gap.Geometry.LocalSourceMeasurability
public import Gap.Core.Measure.ParamIntegral
public import Gap.Core.Transfer.Measurable

/-! # Borel time dependence of scalar heat, its primitive and its first energy -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {X : Type*} [MeasurableSpace X]

theorem primitive_measurable (hn : 0 < n) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ t, 0 ≤ L t) {F : X → Amb n → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun q : X × Amb n => primitive hn (L q.1) (F q.1) q.2) := by
  let G (q : X × Amb n) (a : ℝ) := scalarRotationHeat hn a.toNNReal (F q.1) q.2
  have hm : Measurable (Function.uncurry G) := by
    apply Transfer.moving_scalar hn (q := fun q : (X × Amb n) × ℝ => F q.1.1)
      measurable_snd (measurable_snd.comp measurable_fst)
    exact hF.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_primitive hm.stronglyMeasurable (hL.comp measurable_fst)
    (fun q => h0 q.1)).measurable


theorem energy_measurable {L : X → ℝ} (hL : Measurable L)
    {F : X → Amb n → ℝ} (hm : Measurable (Function.uncurry F))
    (hF : ∀ r, ContDiff ℝ ∞ (F r)) :
    Measurable (fun r => scalarFirstEnergy (L r) (F r)) := by
  have h : Measurable (fun q : X × Amb n =>
      (L q.1)⁻¹ * F q.1 q.2 ^ 2 + ‖gradS (F q.1) q.2‖^2) :=
    (((hL.comp measurable_fst).inv).mul (hm.pow_const (2:ℕ))).add
      ((gradS_parameter_measurable hm hF).norm.pow_const (2:ℕ))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := round n)).measurable

end YauGap.Components
