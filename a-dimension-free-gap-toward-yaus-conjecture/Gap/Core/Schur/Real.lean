module
public import Gap.Core.Schur.Product
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Boundedness, differences and real-valued squared norms -/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace YauGap.Schur
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {τ : Measure Z} {R C : ℝ≥0∞} {K : X → Y → ℝ≥0∞}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v w : Y → E} [SFinite μ] [SFinite ν]

theorem square_real (hv : MemLp v 2 ν) :
    (∫⁻ y, ‖v y‖ₑ^2 ∂ν) = ENNReal.ofReal (∫ y, ‖v y‖^2 ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal (hv.integrable_norm_pow (by norm_num))
    (ae_of_all _ (fun y => sq_nonneg ‖v y‖))]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

theorem square_finite (hv : MemLp v 2 ν) : (∫⁻ y, ‖v y‖ₑ^2 ∂ν) ≠ ⊤ :=
  (square_real hv).trans_ne ENNReal.ofReal_ne_top

theorem Bounds.strong (h : Bounds μ ν K R C) (hv : StronglyMeasurable v) :
    StronglyMeasurable (transform ν K v) :=
  (h.meas.ennreal_toReal.stronglyMeasurable.smul
    (hv.comp_measurable measurable_snd)).integral_prod_right'

theorem Bounds.maps (h : Bounds μ ν K R C) (hR : R ≠ ⊤) (hC : C ≠ ⊤)
    (hm : StronglyMeasurable v) (hv : MemLp v 2 ν) : MemLp (transform ν K v) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (h.strong hm).aestronglyMeasurable).mpr
  refine ⟨((h.strong hm).norm.pow 2).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp only [enorm_pow, enorm_norm]
  exact lt_of_le_of_lt (h.square hm) (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hR hC) (square_finite hv)))

theorem Bounds.contract (h : Bounds μ ν K 1 1) (hm : StronglyMeasurable v) (hv : MemLp v 2 ν) :
    (∫ x, ‖transform ν K v x‖^2 ∂μ) ≤ ∫ y, ‖v y‖^2 ∂ν := by
  have h' := h.square hm
  rw [square_real (h.maps ENNReal.one_ne_top ENNReal.one_ne_top hm hv),
    square_real hv,one_mul,one_mul] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h'

theorem Bounds.sub (h : Bounds μ ν K R C) (hR : R ≠ ⊤) (hC : C ≠ ⊤)
    (hm : StronglyMeasurable v) (hv : MemLp v 2 ν)
    (hn : StronglyMeasurable w) (hw : MemLp w 2 ν) :
    transform ν K (v-w) =ᵐ[μ] transform ν K v - transform ν K w := by
  filter_upwards [h.integrable hR hC hm (square_finite hv),h.integrable hR hC hn (square_finite hw)]
    with x hx hy
  unfold transform
  simp_rw [Pi.sub_apply,smul_sub]
  exact integral_sub hx hy

end YauGap.Schur
