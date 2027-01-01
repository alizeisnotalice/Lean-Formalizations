module

public import Gap.Core.Round
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Tactic

/-! The actual round value, gradient and Hessian graph in (L^2(	au)).
The operator norm on the ambient finite-dimensional endomorphisms gives the
same graph topology as the Hilbert tensor norm in each fixed dimension. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Moving

variable {n : ℕ}

theorem contDiff_roundProj : ContDiff ℝ ∞ (proj (n := n)) := by
  unfold proj
  have hinner : ContDiff ℝ ∞ (fun x : Amb n => innerSL ℝ x) :=
    (innerSL ℝ : Amb n →L[ℝ] _).contDiff
  exact contDiff_const.sub ((hinner.smulRight contDiff_id).const_smul (n : ℝ)⁻¹)

theorem contDiff_roundGrad {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradS f) := by
  unfold gradS gradient
  exact contDiff_roundProj.clm_apply
    ((toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.contDiff.comp (hf.fderiv_right (by simp)))

theorem contDiff_roundHess {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (hessS f) := by
  unfold hessS covD
  exact contDiff_roundProj.clm_comp
    (((contDiff_roundGrad hf).fderiv_right (by simp)).clm_comp contDiff_roundProj)

/-- Continuous fields are square-integrable against every finite measure
supported on the physical round sphere. -/
theorem memLp_roundSupport {F : Type*} [NormedAddCommGroup F]
    {τ : Measure (Amb n)} [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) {f : Amb n → F} (hf : Continuous f) :
    MemLp f 2 τ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [hτ] with x hx
  apply hC
  simpa [mem_sphere, dist_zero_right] using hx

abbrev RoundJetL2 (τ : Measure (Amb n)) :=
  Lp ℝ 2 τ × Lp (Amb n) 2 τ × Lp (End n) 2 τ

/-- The true second-order jet of a smooth ambient restriction. -/
def smoothRoundJet (τ : Measure (Amb n)) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    RoundJetL2 τ :=
  ((memLp_roundSupport hτ hf.continuous).toLp f,
   (memLp_roundSupport hτ (contDiff_roundGrad hf).continuous).toLp (gradS f),
   (memLp_roundSupport hτ (contDiff_roundHess hf).continuous).toLp (hessS f))

/-- Completion of smooth second-order jets for the round Sobolev domain. -/
def roundH2 (τ : Measure (Amb n)) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) : Submodule ℝ (RoundJetL2 τ) :=
  (Submodule.span ℝ (Set.range (fun f : {f : Amb n → ℝ // ContDiff ℝ ∞ f} =>
    smoothRoundJet τ hτ f.val f.property))).topologicalClosure

instance instCompleteSpace_roundH2 (τ : Measure (Amb n)) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) : CompleteSpace (roundH2 τ hτ) :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

def smoothRoundH2 (τ : Measure (Amb n)) [IsFiniteMeasure τ]
    (hτ : ∀ᵐ x ∂τ, ‖x‖ = Real.sqrt n) (f : Amb n → ℝ) (hf : ContDiff ℝ ∞ f) :
    roundH2 τ hτ :=
  ⟨smoothRoundJet τ hτ f hf, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨⟨f, hf⟩, rfl⟩)⟩

end YauGap.Moving
