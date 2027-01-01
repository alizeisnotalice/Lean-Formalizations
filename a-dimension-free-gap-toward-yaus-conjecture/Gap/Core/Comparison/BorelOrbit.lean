module
public import Gap.Core.Transfer.TimeJoint

/-! # Heat orbits and equivariance on bounded Borel charges -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Comparison
open YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

theorem borel_orbit (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hf : Measurable f) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    scalarRotationHeat hn t.toNNReal f x = heatApply (kernel n) t f x := by
  rw [heatApply,ite_eq_right ht.ne']
  exact roundRotationHeat_integral_scalar hn ht hx hf.aestronglyMeasurable

theorem borel_equivariant (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (g : TensorRotationGroup n) {f : Amb n → ℝ} (hf : Measurable f) (x : Amb n) :
    heatApply (kernel n) t (fun y => f ((g : End n) y)) x =
      heatApply (kernel n) t f ((g : End n) x) := by
  let G := Unitary.linearIsometryEquiv g
  let F := fun y => kernel n t (G x) y * f y
  have hF : Measurable F := (kernel_slice hn ht (G x)).continuous.measurable.mul hf
  let hMP := measurePreserving_unitary_round g
  have hI : (∫ y, F y ∂round n) = ∫ y, F (G y) ∂round n := by
    have hEq := integral_map (μ := round n) hMP.measurable.aemeasurable hF.aestronglyMeasurable
    rwa [hMP.map_eq] at hEq
  simp only [heatApply, ite_eq_right ht.ne']
  change (∫ y, kernel n t x y * f (G y) ∂round n) = ∫ y, F y ∂round n
  rw [hI]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  have he : coord (G x) (G y) = coord x y := by
    rw [coord_eq,coord_eq,G.inner_map_map]
  simp only [F,kernel,he]



theorem bounded_factor {X : Type*} [MeasurableSpace X] {μ : Measure X} {r b : X → ℝ}
    (hr : Measurable r) (hb : Integrable b μ) (hM : ∀ x, |r x| ≤ M) :
    Integrable (fun x => r x * b x) μ :=
  hb.bdd_mul hr.aestronglyMeasurable (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hM x))

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {b : X → ℝ} (hb : Measurable b) (hM : ∀ x, |b x| ≤ M) : Integrable b μ :=
  Integrable.of_bound hb.aestronglyMeasurable M
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hM x))

end YauGap.Comparison
