module
public import Gap.Core.Schur.Cauchy
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Schur's test for positive kernels with arbitrary Banach targets -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace YauGap.Schur
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {R C : ℝ≥0∞} {K : X → Y → ℝ≥0∞}

structure Bounds (μ : Measure X) (ν : Measure Y) (K : X → Y → ℝ≥0∞) (R C : ℝ≥0∞) : Prop where
  meas : Measurable (Function.uncurry K)
  rows : ∀ᵐ x ∂μ, (∫⁻ y, K x y ∂ν) ≤ R
  columns : ∀ᵐ y ∂ν, (∫⁻ x, K x y ∂μ) ≤ C

def action (ν : Measure Y) (K : X → Y → ℝ≥0∞) (v : Y → ℝ≥0∞) (x : X) :=
  ∫⁻ y, K x y*v y ∂ν

theorem measurable_action [SFinite ν] (hk : Measurable (Function.uncurry K))
    {v : Y → ℝ≥0∞} (hv : Measurable v) : Measurable (action ν K v) :=
  (hk.mul (hv.comp measurable_snd)).lintegral_prod_right'

theorem Bounds.integrate [SFinite μ] [SFinite ν] (h : Bounds μ ν K R C)
    {v : Y → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ x, action ν K v x ∂μ) ≤ C*(∫⁻ y, v y ∂ν) := by
  have hm : Measurable (Function.uncurry (fun x y => K x y*v y)) :=
    h.meas.mul (hv.comp measurable_snd)
  rw [← lintegral_const_mul _ hv]
  unfold action
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [h.columns] with y hy
  have hk : Measurable (fun x => K x y) := h.meas.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_mul_const _ hk]
  exact mul_le_mul_left hy _

theorem Bounds.schur [SFinite μ] [SFinite ν] (h : Bounds μ ν K R C)
    {v : Y → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ x, (action ν K v x)^2 ∂μ) ≤ R*C*(∫⁻ y, (v y)^2 ∂ν) := by
  have hb : Measurable (fun y => (v y)^2) := hv.pow_const (2:ℕ)
  have hK := measurable_action (ν := ν) h.meas hb
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_right (h.integrate hb) R)
  rw [← lintegral_const_mul _ hK]
  apply lintegral_mono_ae
  filter_upwards [h.rows] with x hx
  have hrow : Measurable (K x) := h.meas.comp (measurable_const.prodMk measurable_id)
  exact (integrated_square ν hrow hv).trans (mul_le_mul_left hx _)

theorem Bounds.mono {K' : X → Y → ℝ≥0∞} (h : Bounds μ ν K R C)
    (hk : Measurable (Function.uncurry K'))
    (hr : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, K' x y ≤ K x y)
    (hc : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, K' x y ≤ K x y) :
    Bounds μ ν K' R C :=
  ⟨hk,(hr.and h.rows).mono fun _ h => (lintegral_mono_ae h.1).trans h.2,
    (hc.and h.columns).mono fun _ h => (lintegral_mono_ae h.1).trans h.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Y → E}

/-- Integral transformation on a strongly measurable Banach-valued source. -/
def transform (ν : Measure Y) (K : X → Y → ℝ≥0∞) (f : Y → E) (x : X) :=
  ∫ y, (K x y).toReal • f y ∂ν

theorem enorm_control (q : ℝ≥0∞) (v : E) : ‖q.toReal • v‖ₑ ≤ q*‖v‖ₑ := by
  rw [← ofReal_norm,norm_smul,Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ofReal_norm]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

omit [MeasurableSpace X] in
theorem transform_le (ν : Measure Y) (K : X → Y → ℝ≥0∞) (f : Y → E) (x : X) :
    ‖transform ν K f x‖ₑ ≤ action ν K (fun y => ‖f y‖ₑ) x :=
  (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun _ => enorm_control _ _)

theorem Bounds.square [SFinite μ] [SFinite ν] (h : Bounds μ ν K R C)
    (hf : StronglyMeasurable f) :
    (∫⁻ x, ‖transform ν K f x‖ₑ^2 ∂μ) ≤ R*C*(∫⁻ y, ‖f y‖ₑ^2 ∂ν) :=
  (lintegral_mono fun x => pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ _)
    (transform_le ν K f x) 2).trans (h.schur hf.eNorm)

theorem Bounds.abs_integrable [SFinite μ] [SFinite ν] (h : Bounds μ ν K R C)
    (hR : R ≠ ⊤) (hC : C ≠ ⊤) (hf : StronglyMeasurable f)
    (hi : (∫⁻ y, ‖f y‖ₑ^2 ∂ν) ≠ ⊤) :
    ∀ᵐ x ∂μ, action ν K (fun y => ‖f y‖ₑ) x < ⊤ := by
  have hs := h.schur hf.eNorm
  have ht := lt_of_le_of_lt hs (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.mul_ne_top hR hC) hi))
  have ha := ae_lt_top ((measurable_action (ν := ν) h.meas hf.eNorm).pow_const (2 : ℕ)) ht.ne
  filter_upwards [ha] with x hx
  refine lt_top_iff_ne_top.mpr ?_
  intro he
  simp [he] at hx

theorem Bounds.integrable [SFinite μ] [SFinite ν] (h : Bounds μ ν K R C)
    (hR : R ≠ ⊤) (hC : C ≠ ⊤) (hf : StronglyMeasurable f)
    (hi : (∫⁻ y, ‖f y‖ₑ^2 ∂ν) ≠ ⊤) :
    ∀ᵐ x ∂μ, Integrable (fun y => (K x y).toReal • f y) ν := by
  filter_upwards [h.abs_integrable hR hC hf hi] with x hx
  have hk : Measurable (K x) := h.meas.comp (measurable_const.prodMk measurable_id)
  refine ⟨(hk.ennreal_toReal.stronglyMeasurable.smul hf).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  exact lt_of_le_of_lt (lintegral_mono fun _ => enorm_control _ _) hx

end YauGap.Schur
