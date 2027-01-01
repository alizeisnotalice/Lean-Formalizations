module

public import Gap.Selection.ContinuousRoundValue
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ}

abbrev UnitValues (n : ℕ) := C(RoundSphere n, ℝ)

def uniformPotentialPerturbation (a b : ℝ) (σ : UnitValues n) :
    UnitValues n →L[ℝ] UnitValues n :=
  uniformRoundResolvent n a b * ContinuousLinearMap.mul ℝ _ (a • 1 - σ)

theorem norm_uniformPotentialPerturbation_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (σ : UnitValues n) (hσ : ∀ q, 0 < σ q ∧ σ q ≤ a) :
    ‖uniformPotentialPerturbation a b σ‖ < 1 := by
  obtain ⟨q₀, hq₀⟩ := σ.continuous.exists_forall_le' (unitBasePoint n)
    (by simp [cocompact_eq_bot])
  have hgap : ‖(a • 1 - σ : UnitValues n)‖ ≤ a - σ q₀ := by
    apply (ContinuousMap.norm_le _ (sub_nonneg.mpr (hσ q₀).2)).mpr
    intro q
    change ‖a * 1 - σ q‖ ≤ a - σ q₀
    rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hσ q).2)]
    exact sub_le_sub_left (hq₀ q) a
  calc
    _ ≤ ‖uniformRoundResolvent n a b‖ * ‖ContinuousLinearMap.mul ℝ (UnitValues n) (a • 1 - σ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ a⁻¹ * (a - σ q₀) := by
      refine mul_le_mul (norm_uniformRoundResolvent_le ha hb) ?_ (norm_nonneg _) (by positivity)
      exact (ContinuousLinearMap.opNorm_mul_apply_le _ _ _).trans hgap
    _ < 1 := by
      rw [← div_eq_inv_mul, div_lt_iff₀ ha, one_mul]
      exact sub_lt_self _ (hσ q₀).1

theorem isUnit_one_sub_uniformPotentialPerturbation {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (σ : UnitValues n) (hσ : ∀ q, 0 < σ q ∧ σ q ≤ a) :
    IsUnit (1 - uniformPotentialPerturbation a b σ) :=
  by
  let B := uniformPotentialPerturbation a b σ
  exact ⟨Units.oneSub B (norm_uniformPotentialPerturbation_lt_one ha hb σ hσ), rfl⟩

/-- The continuous potential resolvent, as a uniformly convergent Neumann
inversion of the constant shift. Its parameters are actual continuous
scalar coefficients and loads on the sphere. -/
def uniformPotentialResolvent (a b : ℝ) (σ : UnitValues n) :
    UnitValues n →L[ℝ] UnitValues n :=
  Ring.inverse (1 - uniformPotentialPerturbation a b σ) * uniformRoundResolvent n a b

theorem uniformPotentialResolvent_fixed {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (σ : UnitValues n) (hσ : ∀ q, 0 < σ q ∧ σ q ≤ a) (g : UnitValues n) :
    uniformPotentialResolvent a b σ g =
      uniformRoundResolvent n a b (g + (a • 1 - σ) * uniformPotentialResolvent a b σ g) := by
  let B := uniformPotentialPerturbation a b σ
  let K := uniformRoundResolvent n a b
  let u := uniformPotentialResolvent a b σ g
  have hId : (1 - B) * uniformPotentialResolvent a b σ = K := by
    rw [uniformPotentialResolvent, ← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_one_sub_uniformPotentialPerturbation ha hb σ hσ),
      one_mul]
  have h := congrArg (fun U : UnitValues n →L[ℝ] UnitValues n => U g) hId
  change u - K ((a • 1 - σ) * u) = K g at h
  change u = K (g + (a • 1 - σ) * u)
  rw [map_add]
  exact sub_eq_iff_eq_add.mp h

theorem uniformPotentialResolvent_unique {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (σ : UnitValues n) (hσ : ∀ q, 0 < σ q ∧ σ q ≤ a) {g u : UnitValues n}
    (h : u = uniformRoundResolvent n a b (g + (a • 1 - σ) * u)) :
    u = uniformPotentialResolvent a b σ g := by
  let B := uniformPotentialPerturbation a b σ
  let K := uniformRoundResolvent n a b
  let W := 1 - B
  have hu : W u = K g := by
    change u - K ((a • 1 - σ) * u) = K g
    have he : u = K g + K ((a • 1 - σ) * u) := by simpa only [map_add] using h
    exact (congrArg (fun x => x - K ((a • 1 - σ) * u)) he).trans (add_sub_cancel_right _ _)
  have hId : Ring.inverse W * W = 1 :=
    Ring.inverse_mul_cancel _ (isUnit_one_sub_uniformPotentialPerturbation ha hb σ hσ)
  have he : Ring.inverse W (W u) = u :=
    congrArg (fun U : UnitValues n →L[ℝ] UnitValues n => U u) hId
  rw [hu] at he
  exact he.symm

end YauGap.Selection
