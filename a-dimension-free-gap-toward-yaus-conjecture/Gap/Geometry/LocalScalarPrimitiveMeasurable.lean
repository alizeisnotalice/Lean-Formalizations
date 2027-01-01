module

public import Gap.Geometry.LocalHeatMeasurability
public import Gap.Geometry.RoundHeatGradient
public import Gap.Core.Transfer.Instant

/-! # A jointly Borel choice of scalar heat primitive on the sphere -/

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace YauGap.Recovery YauGap.Selection
open scoped ContDiff InnerProductSpace Interval
namespace YauGap.Geometry

variable {n : ℕ} {X : Type*} [MeasurableSpace X]

def scalarRotationPrimitive (hn : 0 < n) (L : ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ r in 0..L, scalarRotationHeat hn r.toNNReal f x

theorem scalar_rotation_primitive_smooth (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarRotationPrimitive hn L f) := by
  let k : Amb n → End n → ℝ := fun x A => f (A x)
  have hk : ContDiff ℝ ∞ (Function.uncurry k) :=
    hf.comp (contDiff_snd.clm_apply contDiff_fst)
  exact intervalIntegral_rotationHeat_contDiff hn hL hk

theorem scalar_rotation_primitive_measurable (hn : 0 < n) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ r, 0 ≤ L r) {f : X → Amb n → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : X × Amb n => scalarRotationPrimitive hn (L q.1) (f q.1) q.2) := by
  let G (q : X × Amb n) (a : ℝ) := scalarRotationHeat hn a.toNNReal (f q.1) q.2
  have hm : Measurable (Function.uncurry G) := by
    apply Transfer.moving_scalar hn (q := fun q : (X × Amb n) × ℝ => f q.1.1)
      measurable_snd (measurable_snd.comp measurable_fst)
    exact hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  exact (measurable_primitive hm.stronglyMeasurable (hL.comp measurable_fst)
    (fun q => h0 q.1)).measurable

theorem scalar_rotation_primitive_eq (hn : 0 < n) {f : Amb n → ℝ} (hf : Continuous f)
    {l : ℝ} (hl : 0 ≤ l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    scalarRotationPrimitive hn l f x = Endpoint.roundHeatPrimitive n l f x := by
  unfold Endpoint.roundHeatPrimitive scalarRotationPrimitive
  simp only [intervalIntegral.integral_of_le hl]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact scalarRotationHeat_eq_heatApply hn hr.1 hf hx

theorem hessS_eqOn_round (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, ‖x‖ = Real.sqrt n → f x = g x)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    hessS f x = hessS g x := by
  ext1 u
  change proj x (fderiv ℝ (gradS f) x (proj x u)) = proj x (fderiv ℝ (gradS g) x (proj x u))
  rw [fderiv_eqOn_round_tangent hn (contDiff_gradS hf) (contDiff_gradS hg)
    (fun y hy => gradS_eqOn_round hn hf hg he hy) hx (proj_tangent hn hx u)]

end YauGap.Geometry
