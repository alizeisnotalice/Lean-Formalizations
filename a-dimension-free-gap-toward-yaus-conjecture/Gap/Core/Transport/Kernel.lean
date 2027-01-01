module
public import Gap.Core.Transport.Residence
public import Gap.Core.Schur.Bound

/-! # Measurable nonnegative kernel for a round heat primitive -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

/-- At a diagonal point the primitive may be infinite. The kernel is not
converted to a real number until after establishing the row estimates. -/
def primitiveKernel (u : ℝ) (x y : Amb n) :=
  ∫⁻ l in Ioo 0 u, ENNReal.ofReal (kernel n l x y)

theorem primitive_measurable {X : Type*} [MeasurableSpace X] {u : X → ℝ} {x y : X → Amb n}
    (hu : Measurable u) (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun p => primitiveKernel (u p) (x p) (y p)) := by
  let I := {p : X × ℝ | 0 < p.2 ∧ p.2 < u p.1}
  have hI : MeasurableSet I := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hu.comp measurable_fst))
  let K (p : X × ℝ) := ENNReal.ofReal (kernel n p.2 (x p.1) (y p.1))
  have hk : Measurable K := (Transfer.kernel_measurable measurable_snd
    (hx.comp measurable_fst) (hy.comp measurable_fst)).ennreal_ofReal
  have hh := (hk.indicator hI).lintegral_prod_right' (ν := (volume : Measure ℝ))
  have he (a : X) : primitiveKernel (u a) (x a) (y a) = ∫⁻ l, I.indicator K (a,l) := by
    unfold primitiveKernel
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro l
    by_cases hl : l ∈ Ioo 0 (u a)
    · rw [indicator_of_mem hl,indicator_of_mem (show (a,l) ∈ I from hl)]
    · rw [indicator_of_notMem hl,indicator_of_notMem (show (a,l) ∉ I from hl)]
  simp_rw [he]
  exact hh

theorem primitive_symm (u : ℝ) (x y : Amb n) : primitiveKernel u x y = primitiveKernel u y x := by
  apply lintegral_congr
  intro l
  rw [kernel_symm l x y]

theorem primitive_row (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hr : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (r t : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ y, primitiveKernel (r*t) x y ∂σ) = primitiveMass σ r t x := by
  have hm : Measurable (Function.uncurry (fun y l => ENNReal.ofReal (kernel n l x y))) :=
    (Transfer.kernel_measurable measurable_snd measurable_const measurable_fst).ennreal_ofReal
  unfold primitiveKernel primitiveMass
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  let E := Metric.sphere (0:Amb n) (Real.sqrt n)
  have he : ∀ᵐ y ∂σ, y ∈ E := hr.mono fun _ hy => mem_sphere_zero_iff_norm.mpr hy
  have hi : Integrable (kernel n l x) σ := by
    rw [← Measure.restrict_eq_self_of_ae_mem he]
    exact (kernel_slice hn hl.1 x).continuous.continuousOn.integrableOn_compact
      (isCompact_sphere _ _)
  exact (ofReal_integral_eq_lintegral_ofReal hi (hr.mono fun y hy =>
    (kernel_positive hn hl.1 hx hy).le)).symm

end YauGap.Transport
