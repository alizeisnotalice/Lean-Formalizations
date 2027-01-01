module

public import Gap.Selection.PhysicalResolventLink
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Moving ContinuousLinearMap

variable {n : ℕ} {ρ : Amb n → ℝ}

/-- Literal graph load at the positive scale `exp(-t)`. -/
def logScaleGraphLoad (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (t : ℝ) :
    RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ) :=
  weightedH2Value p + Real.exp (-t) • weightedH2X p hρ 1

theorem logScaleGraphLoad_invertible (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) (t : ℝ) : (logScaleGraphLoad p hρ t).IsInvertible := by
  refine ⟨weightedGraphShift hn p hρ (Real.exp_pos (-t)), ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  change weightedGraphShift hn p hρ (Real.exp_pos (-t)) u = logScaleGraphLoad p hρ t u
  rw [weightedGraphShift_apply, weightedH2X_scale]
  rfl

def logScaleGraphInverse (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (t : ℝ) :
    Lp ℝ 2 (weighted ρ) →L[ℝ] RoundDomain n :=
  (logScaleGraphLoad p hρ t).inverse

theorem logScaleGraphInverse_eq (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (t : ℝ) : logScaleGraphInverse p hρ t =
      (weightedGraphShift hn p hρ (Real.exp_pos (-t))).symm.toContinuousLinearMap := by
  have h : (weightedGraphShift hn p hρ (Real.exp_pos (-t))).toContinuousLinearMap =
      logScaleGraphLoad p hρ t := by
    apply ContinuousLinearMap.ext
    intro u
    change weightedGraphShift hn p hρ (Real.exp_pos (-t)) u = logScaleGraphLoad p hρ t u
    rw [weightedGraphShift_apply, weightedH2X_scale]
    rfl
  unfold logScaleGraphInverse
  rw [← h, inverse_equiv]

theorem logScaleGraphInverse_contDiff (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) : ContDiff ℝ ∞ (logScaleGraphInverse p hρ) := by
  letI : NormedSpace ℝ (RoundDomain n →L[ℝ] Lp ℝ 2 (weighted ρ)) :=
    ContinuousLinearMap.toNormedSpace
  have hScaled : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t) • weightedH2X p hρ 1) := by
    exact (Real.contDiff_exp.comp contDiff_neg).smul_const (weightedH2X p hρ 1)
  have hLoad : ContDiff ℝ ∞ (logScaleGraphLoad p hρ) :=
    contDiff_const.add hScaled
  apply contDiff_iff_contDiffAt.2
  intro t
  exact (logScaleGraphLoad_invertible hn p hρ t).contDiffAt_map_inverse.comp t hLoad.contDiffAt

/-- Resolvent difference identity on the actual weighted graph. -/
theorem logScaleGraphInverse_sub (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (s t : ℝ) (f : Lp ℝ 2 (weighted ρ)) :
    logScaleGraphInverse p hρ t f - logScaleGraphInverse p hρ s f =
      (Real.exp (-s) - Real.exp (-t)) •
        logScaleGraphInverse p hρ t (weightedH2X p hρ 1 (logScaleGraphInverse p hρ s f)) := by
  let L := logScaleGraphLoad p hρ
  let Q := logScaleGraphInverse p hρ
  let D := weightedH2X p hρ 1
  let V := weightedH2Value p
  let a := Q s f
  have h (v : ℝ) (g : Lp ℝ 2 (weighted ρ)) : L v (Q v g) = g :=
    (logScaleGraphLoad_invertible hn p hρ v).self_apply_inverse g
  have hInj : Function.Injective (L t) := by
    apply Function.LeftInverse.injective (g := Q t)
    exact (logScaleGraphLoad_invertible hn p hρ t).inverse_apply_self
  apply hInj
  change L t (Q t f - a) = L t ((Real.exp (-s)-Real.exp (-t)) • Q t (D a))
  rw [map_sub, h t f, map_smul, h t (D a), ← h s f]
  change (V a + Real.exp (-s) • D a) - (V a + Real.exp (-t) • D a) =
    (Real.exp (-s)-Real.exp (-t)) • D a
  module

/-- Differentiation with respect to negative logarithmic scale takes place
in the graph norm, not merely in the value space. -/
theorem logScaleGraphInverse_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (t : ℝ) (f : Lp ℝ 2 (weighted ρ)) :
    HasDerivAt (fun s => logScaleGraphInverse p hρ s f)
      (Real.exp (-t) • logScaleGraphInverse p hρ t
        (weightedH2X p hρ 1 (logScaleGraphInverse p hρ t f))) t := by
  let Q := logScaleGraphInverse p hρ
  let D := weightedH2X p hρ 1
  let y := D (Q t f)
  have hC : DifferentiableAt ℝ (fun v => Q v y) t :=
    ((logScaleGraphInverse_contDiff hn p hρ).differentiable (by simp) t).clm_apply
      (differentiableAt_const y)
  have hE : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-t)) t := by
    simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
  have hS := (hE.const_sub (Real.exp (-t))).smul hC.hasDerivAt
  simp only [sub_self,zero_smul,zero_add,neg_neg] at hS
  have hI := hS.const_add (Q t f)
  refine hI.congr_of_eventuallyEq ?_
  filter_upwards with v
  change Q v f = Q t f + (Real.exp (-t)-Real.exp (-v)) • Q v y
  exact (sub_eq_iff_eq_add.mp (logScaleGraphInverse_sub hn p hρ t v f)).trans (add_comm _ _)

end YauGap.Selection
