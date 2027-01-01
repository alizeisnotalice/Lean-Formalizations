module
public import Gap.Core.Transport.Kernel

/-! # Bochner identification of the heat primitive for square-integrable densities -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def integrateHeat (u : ℝ) (σ : Measure (Amb n)) (v : Amb n → E) (x : Amb n) :=
  ∫ l in Ioo 0 u, ∫ y, kernel n l x y • v y ∂σ

theorem heat_integrable (hn : 0 < n) {σ : Measure (Amb n)} [SFinite σ]
    (hr : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (u : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {v : Amb n → E} (hv : StronglyMeasurable v)
    (hi : (∫⁻ y, primitiveKernel u x y * ‖v y‖ₑ ∂σ) < ⊤) :
    Integrable (fun q : ℝ × Amb n => kernel n q.1 x q.2 • v q.2)
      ((volume.restrict (Ioo 0 u)).prod σ) := by
  have hk : Measurable (fun q : ℝ × Amb n => kernel n q.1 x q.2) :=
    Transfer.kernel_measurable measurable_fst measurable_const measurable_snd
  have hm : StronglyMeasurable (fun q : ℝ × Amb n => kernel n q.1 x q.2 • v q.2) := hk.stronglyMeasurable.smul (hv.comp_measurable measurable_snd)
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
  apply lt_of_le_of_lt _ hi
  apply lintegral_mono_ae
  filter_upwards [hr] with y hy
  have hl : Measurable (fun l => kernel n l x y) :=
    Transfer.kernel_measurable measurable_id measurable_const measurable_const
  unfold primitiveKernel
  rw [← lintegral_mul_const _ hl.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hlt
  have hp := (kernel_positive hn hlt.1 hx hy).le
  rw [← ofReal_norm,norm_smul,Real.norm_of_nonneg hp,ENNReal.ofReal_mul hp,ofReal_norm]

theorem heat_eq (hn : 0 < n) {σ : Measure (Amb n)} [SFinite σ]
    (hr : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) (u : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {v : Amb n → E} (hv : StronglyMeasurable v)
    (hi : (∫⁻ y, primitiveKernel u x y * ‖v y‖ₑ ∂σ) < ⊤) :
    integrateHeat u σ v x = ∫ y, (primitiveKernel u x y).toReal • v y ∂σ := by
  unfold integrateHeat
  rw [integral_integral_swap (heat_integrable hn hr u hx hv hi)]
  apply integral_congr_ae
  filter_upwards [hr] with y hy
  have hl : Measurable (fun l => kernel n l x y) :=
    Transfer.kernel_measurable measurable_id measurable_const measurable_const
  have hp : 0 ≤ᵐ[volume.restrict (Ioo 0 u)] (fun l => kernel n l x y) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hh => (kernel_positive hn hh.1 hx hy).le
  rw [integral_smul_const,integral_eq_lintegral_of_nonneg_ae hp hl.aestronglyMeasurable]
  rfl

end YauGap.Transport
