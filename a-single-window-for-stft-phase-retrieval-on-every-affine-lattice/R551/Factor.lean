module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

/-!
Finite Gram feasibility, as used in Section 5 of the manuscript.

`quadraticFeasible u a` is the quadratic-form formulation of positivity of
the Gram matrix after subtracting `a a*`.  It is meaningful even when the
sample vectors are linearly dependent.  This file proves the implication
from a unit-ball signal to that condition and records the exact
Fréchet--Riesz bridge between signals and bounded linear functionals.
-/

noncomputable section

namespace R551

open scoped InnerProductSpace

open scoped BigOperators

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The linear combination of the finite sample family with coefficients `c`. -/
def analysisVector (u : ι → E) (c : ι → ℂ) : E := ∑ i, c i • u i

/-- The finite coefficient pairing used by the Gram quadratic form. -/
def coefficientPairing (a c : ι → ℂ) : ℂ := ∑ i, c i * a i

/-- Positivity of the finite Gram form after subtracting the rank-one
coefficient form.  This is the scalar quadratic-form version of
`G - a a* ⪰ 0`. -/
def quadraticFeasible (u : ι → E) (a : ι → ℂ) : Prop :=
  ∀ c : ι → ℂ, ‖coefficientPairing a c‖ ≤ ‖analysisVector u c‖

/-- A unit-ball vector gives a feasible finite Gram datum. -/
theorem quadraticFeasible_of_signal (u : ι → E) (f : E) (hf : ‖f‖ ≤ 1) :
    quadraticFeasible u (fun i => ⟪f, u i⟫_ℂ) := by
  intro c
  have hpair : coefficientPairing (fun i => ⟪f, u i⟫_ℂ) c =
      ⟪f, analysisVector u c⟫_ℂ := by
    simp only [coefficientPairing, analysisVector, inner_sum, inner_smul_right]
  rw [hpair]
  calc
    ‖⟪f, analysisVector u c⟫_ℂ‖ ≤ ‖f‖ * ‖analysisVector u c‖ := norm_inner_le_norm _ _
    _ ≤ 1 * ‖analysisVector u c‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = ‖analysisVector u c‖ := one_mul _

/-- The quadratic condition forces coefficient data to respect every linear
dependency in the sample family. -/
theorem coefficientPairing_eq_zero_of_analysisVector_eq_zero
    {u : ι → E} {a c : ι → ℂ} (h : quadraticFeasible u a)
    (hc : analysisVector u c = 0) : coefficientPairing a c = 0 := by
  have hnorm : ‖coefficientPairing a c‖ ≤ 0 := by simpa [hc] using h c
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))

/-- The Gram data of a signal is equivalently represented by a contractive
continuous linear functional.  This uses Fréchet--Riesz and keeps the
ambient Hilbert space, including arbitrary linear dependencies, intact. -/
theorem exists_signal_iff_exists_contractive_functional (u : ι → E) (a : ι → ℂ) :
    (∃ f : E, ‖f‖ ≤ 1 ∧ ∀ i, a i = ⟪f, u i⟫_ℂ) ↔
      (∃ ℓ : E →L[ℂ] ℂ, ‖ℓ‖ ≤ 1 ∧ ∀ i, a i = ℓ (u i)) := by
  constructor
  · rintro ⟨f, hf, hvalues⟩
    refine ⟨InnerProductSpace.toDual ℂ E f, ?_, ?_⟩
    · simpa using hf
    · intro i
      simpa [InnerProductSpace.toDual_apply_apply] using hvalues i
  · rintro ⟨ℓ, hℓ, hvalues⟩
    refine ⟨(InnerProductSpace.toDual ℂ E).symm ℓ, ?_, ?_⟩
    · simpa using hℓ
    · intro i
      have heq : InnerProductSpace.toDual ℂ E ((InnerProductSpace.toDual ℂ E).symm ℓ) = ℓ :=
        (InnerProductSpace.toDual ℂ E).apply_symm_apply ℓ
      calc
        a i = ℓ (u i) := hvalues i
        _ = (InnerProductSpace.toDual ℂ E ((InnerProductSpace.toDual ℂ E).symm ℓ)) (u i) :=
          congrArg (fun F : E →L[ℂ] ℂ => F (u i)) heq.symm
        _ = _ := rfl

/-- In particular, every contractive functional produces the finite Gram
quadratic inequality used by the programme. -/
theorem quadraticFeasible_of_contractive_functional
    (u : ι → E) (ℓ : E →L[ℂ] ℂ) (hℓ : ‖ℓ‖ ≤ 1) :
    quadraticFeasible u (fun i => ℓ (u i)) := by
  intro c
  have hpair : coefficientPairing (fun i => ℓ (u i)) c = ℓ (analysisVector u c) := by
    simp only [coefficientPairing, analysisVector, map_sum, map_smul, smul_eq_mul]
  rw [hpair]
  calc
    ‖ℓ (analysisVector u c)‖ ≤ ‖ℓ‖ * ‖analysisVector u c‖ := ℓ.le_opNorm _
    _ ≤ 1 * ‖analysisVector u c‖ := mul_le_mul_of_nonneg_right hℓ (norm_nonneg _)
    _ = ‖analysisVector u c‖ := one_mul _

/-- The finite Gram quadratic inequality characterizes the joint
measurement vectors of the closed unit ball, including singular Gram data. -/
theorem quadraticFeasible_iff_signal (u : ι → E) (a : ι → ℂ) :
    quadraticFeasible u a ↔ (∃ f : E, ‖f‖ ≤ 1 ∧ ∀ i, a i = ⟪f, u i⟫_ℂ) := by
  classical
  refine ⟨fun ha => ?_, ?_⟩
  · let A : (ι → ℂ) →ₗ[ℂ] E :=
      LinearMap.lsum ℂ (fun _ : ι => ℂ) ℂ (fun i => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (u i))
    let B : (ι → ℂ) →ₗ[ℂ] ℂ :=
      LinearMap.lsum ℂ (fun _ : ι => ℂ) ℂ (fun i => (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (a i))
    have hA (c : ι → ℂ) : A c = analysisVector u c := by
      simp [A, LinearMap.lsum_apply, analysisVector]
    have hB (c : ι → ℂ) : B c = coefficientPairing a c := by
      simp [B, LinearMap.lsum_apply, coefficientPairing, smul_eq_mul]
    have hker : LinearMap.ker A ≤ LinearMap.ker B := by
      intro c hc
      apply LinearMap.mem_ker.mpr
      rw [hB]
      apply coefficientPairing_eq_zero_of_analysisVector_eq_zero ha
      rw [← hA]
      exact hc
    let L := ((LinearMap.ker A).liftQ B hker).comp A.quotKerEquivRange.symm.toLinearMap
    have hL (c : ι → ℂ) : L (A.rangeRestrict c) = B c := by
      change ((LinearMap.ker A).liftQ B hker) (A.quotKerEquivRange.symm ⟨A c, _⟩) = B c
      rw [A.quotKerEquivRange_symm_apply_image]
      rfl
    have hbound (x : LinearMap.range A) : ‖L x‖ ≤ 1 * ‖x‖ := by
      obtain ⟨c, rfl⟩ := LinearMap.surjective_rangeRestrict A x
      rw [hL, hB, one_mul]
      change ‖coefficientPairing a c‖ ≤ ‖A c‖
      rw [hA]
      exact ha c
    let ℓ := L.mkContinuous 1 hbound
    obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq (LinearMap.range A) ℓ
    apply (exists_signal_iff_exists_contractive_functional u a).mpr
    refine ⟨g, hnorm.trans_le (L.mkContinuous_norm_le zero_le_one hbound), fun i => ?_⟩
    have hui : A (Pi.single i 1) = u i := by simp [A, LinearMap.lsum_piSingle]
    have hai : B (Pi.single i 1) = a i := by
      rw [hB]
      simp [coefficientPairing, Pi.single_apply]
    simpa [ℓ, hL, hui, hai] using (hg (A.rangeRestrict (Pi.single i 1))).symm
  · rintro ⟨f, hf, hvalues⟩
    have heq : a = fun i => ⟪f, u i⟫_ℂ := funext hvalues
    rw [heq]
    exact quadraticFeasible_of_signal u f hf

/-- The scalar quadratic form for the manuscript's inner product convention. -/
def gramFeasible (u : ι → E) (a : ι → ℂ) : Prop :=
  quadraticFeasible u (fun i => star (a i))

theorem gramFeasible_iff_signal (u : ι → E) (a : ι → ℂ) :
    gramFeasible u a ↔ (∃ f : E, ‖f‖ ≤ 1 ∧ ∀ i, a i = ⟪u i, f⟫_ℂ) := by
  rw [gramFeasible, quadraticFeasible_iff_signal]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  constructor
  · intro h
    have hs := congrArg star h
    simpa [inner_conj_symm] using hs
  · intro h
    rw [h]
    exact inner_conj_symm _ _

end R551
