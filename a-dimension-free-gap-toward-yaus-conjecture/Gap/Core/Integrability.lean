module

public import Gap.Core.Stress
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Integrability on the original probability, including singular laws -/

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped InnerProductSpace ContDiff Topology

namespace YauGap

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n}

theorem IsStress.integrable {F : Type*} [NormedAddCommGroup F] (h : IsStress τ A)
    {f : Amb n → F} (hf : Continuous f) : Integrable f τ := by
  have : IsProbabilityMeasure τ := h.1
  have hs : ∀ᵐ x ∂τ, x ∈ sphere (0 : Amb n) (Real.sqrt n) := by
    simpa only [mem_sphere, dist_zero_right] using h.2.1
  have hi := hf.continuousOn.integrableOn_compact (μ := τ)
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hs] at hi

theorem IsStress.energy_nonneg (h : IsStress τ A) (f : Amb n → ℝ) : 0 ≤ energy τ A f := by
  apply integral_nonneg_of_ae
  filter_upwards [h.2.2.2.1] with x hx
  exact hx.2.2.1 _

theorem massSq_nonneg {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    0 ≤ massSq μ f := integral_nonneg fun _ => sq_nonneg _

theorem variance_nonneg {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    0 ≤ variance μ f := integral_nonneg fun _ => sq_nonneg _

theorem IsStress.energy_integrable (h : IsStress τ A) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Integrable (fun x => ⟪A x (gradient f x), gradient f x⟫_ℝ) τ := by
  have hg : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (Amb n)).symm.continuous.comp (hf.continuous_fderiv (by simp))
  refine (h.integrable (hg.norm.pow 2)).mono' ?_ ?_
  · have ce : Continuous (fun p : End n × Amb n => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact (ce.comp_aestronglyMeasurable
      (h.2.2.1.prodMk hg.aestronglyMeasurable)).inner hg.aestronglyMeasurable
  · filter_upwards [h.2.2.2.1] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.2.2.1 _)]
    exact hx.2.2.2.1 _

theorem IsStress.variance_eq (h : IsStress τ A) {f : Amb n → ℝ} (hf : Continuous f) :
    variance τ f = massSq τ f - (∫ x, f x ∂τ) ^ 2 := by
  have : IsProbabilityMeasure τ := h.1
  let m := ∫ x, f x ∂τ
  have hm : ∀ x, (f x - m) ^ 2 = (f x ^ 2 - (2 * m) * f x) + m ^ 2 := fun x => by ring
  change ∫ x, (f x - m) ^ 2 ∂τ = _ - m ^ 2
  simp_rw [hm]
  have hi : Integrable (fun x => f x ^ 2) τ := h.integrable (hf.pow 2)
  have hj : Integrable (fun x => 2 * m * f x) τ := (h.integrable hf).const_mul _
  have hk : Integrable (fun x => f x ^ 2 - 2 * m * f x) τ := hi.sub hj
  rw [integral_add hk (integrable_const (m ^ 2)), integral_sub hi hj,
      integral_const_mul, integral_const,
      probReal_univ, one_smul]
  change massSq τ f - (2 * m) * m + m ^ 2 = _
  ring

theorem IsStress.variance_le (h : IsStress τ A) {f : Amb n → ℝ} (hf : Continuous f) :
    variance τ f ≤ massSq τ f := by
  rw [h.variance_eq hf]
  exact sub_le_self _ (sq_nonneg _)

end YauGap
