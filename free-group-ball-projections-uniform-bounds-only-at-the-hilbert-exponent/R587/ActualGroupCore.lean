module
public import R587.PublicPaperVocabulary
public import Mathlib
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finsupp.Basic

@[expose] public section
namespace R587
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder Pointwise
open Finset Matrix
noncomputable section

-- R587.FreeRankTwo is defined in the literal public mathematical vocabulary.

-- R587.GroupHilbert is defined in the literal public mathematical vocabulary.

-- R587.shiftIso is defined in the literal public mathematical vocabulary.

-- R587.leftRegular is defined in the literal public mathematical vocabulary.

-- R587.leftRegular_apply is defined in the literal public mathematical vocabulary.


-- R587.leftRegular_mul is defined in the literal public mathematical vocabulary.

-- R587.leftRegular_one is defined in the literal public mathematical vocabulary.


-- R587.leftRegular_star is defined in the literal public mathematical vocabulary.

-- R587.leftRegular_range_star is defined in the literal public mathematical vocabulary.


-- R587.groupVNStarAlg is defined in the literal public mathematical vocabulary.

-- R587.groupVNStarAlg_carrier is defined in the literal public mathematical vocabulary.

-- R587.groupVN is defined in the literal public mathematical vocabulary.

-- R587.groupVN_carrier is defined in the literal public mathematical vocabulary.

-- R587.leftRegular_mem_groupVN is defined in the literal public mathematical vocabulary.

-- R587.groupAlgebraOp is defined in the literal public mathematical vocabulary.


-- R587.groupAlgebraOp_mem_groupVN is defined in the literal public mathematical vocabulary.

-- R587.deltaIdentity is defined in the literal public mathematical vocabulary.

-- R587.groupVectorTrace is defined in the literal public mathematical vocabulary.


lemma groupAlgebraOp_apply {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ)
    (x : GroupHilbert Γ) (t : Γ) :
    (groupAlgebraOp f x) t = ∑ g ∈ f.support, f g * x (g⁻¹*t) := by
  classical
  simp [groupAlgebraOp, Finsupp.sum, _root_.sum_apply,
    lp.coeFn_sum, Finset.sum_apply]

lemma groupAlgebraOp_deltaIdentity {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (f : Γ →₀ ℂ) (t : Γ) : (groupAlgebraOp f deltaIdentity) t = f t := by
  classical
  rw [groupAlgebraOp_apply]
  unfold deltaIdentity
  by_cases ht : t ∈ f.support
  · rw [Finset.sum_eq_single_of_mem t ht]
    · simp [lp.single_apply_self]
    · intro b hb hbt
      have hz : b⁻¹*t ≠ 1 := by
        intro h
        have := congrArg (fun v => b*v) h
        simp [← mul_assoc] at this
        exact hbt this.symm
      rw [lp.single_apply_ne _ _ _ hz]
      simp
  · have hzero : f t = 0 := Finsupp.notMem_support_iff.mp ht
    rw [hzero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbt : b ≠ t := fun heq => ht (heq ▸ hb)
    have hz : b⁻¹*t ≠ 1 := by
      intro h
      have := congrArg (fun v => b*v) h
      simp [← mul_assoc] at this
      exact hbt this.symm
    rw [lp.single_apply_ne _ _ _ hz]
    simp

lemma groupVectorTrace_groupAlgebra {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (f : Γ →₀ ℂ) : groupVectorTrace (groupAlgebraOp f) = f 1 := by
  unfold groupVectorTrace deltaIdentity
  rw [lp.inner_single_left]
  change ⟪(1 : ℂ), (groupAlgebraOp f deltaIdentity) 1⟫_ℂ = _
  rw [groupAlgebraOp_deltaIdentity]
  simp [RCLike.inner_apply]

lemma groupAlgebraOp_injective {Γ : Type*} [Group Γ] [DecidableEq Γ] :
    Function.Injective (groupAlgebraOp (Γ := Γ)) := by
  intro f g h
  ext t
  have hh := congrArg (fun A : GroupHilbert Γ →L[ℂ] GroupHilbert Γ =>
    (A deltaIdentity) t) h
  simpa [groupAlgebraOp_deltaIdentity] using hh

/-- Actual tracial p-expression on the finite group-algebra core:
(τ((A* A)^(p/2)))^(1/p), using real continuous functional calculus. -/
def groupCoreLp {Γ : Type*} [Group Γ] [DecidableEq Γ] (p : ℝ)
    (f : Γ →₀ ℂ) : ℝ :=
  let A := groupAlgebraOp f
  let B := cfc (fun t : ℝ => Real.rpow t (p/2)) (star A * A)
  Real.rpow (groupVectorTrace B).re (1/p)


lemma groupCoreLp_cfc_valid {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) {p : ℝ}
    (hp : 0 < p) :
    IsSelfAdjoint (star (groupAlgebraOp f) * groupAlgebraOp f) ∧
      ContinuousOn (fun t : ℝ => Real.rpow t (p/2))
        (spectrum ℝ (star (groupAlgebraOp f) * groupAlgebraOp f)) :=
  ⟨IsSelfAdjoint.star_mul_self _, (Real.continuous_rpow_const (by positivity)).continuousOn⟩

lemma groupCoreLp_two {Γ : Type*} [Group Γ] [DecidableEq Γ] (f : Γ →₀ ℂ) :
    groupCoreLp 2 f = ‖groupAlgebraOp f deltaIdentity‖ := by
  unfold groupCoreLp
  dsimp only
  have h22 : (2 : ℝ)/2=1 := by norm_num
  simp only [h22, Real.rpow_one]
  have hf : (fun t : ℝ => Real.rpow t 1) = (fun t : ℝ => t) := by
    funext t
    exact Real.rpow_one t
  rw [hf, cfc_id' ℝ (star (groupAlgebraOp f) * groupAlgebraOp f)
    (IsSelfAdjoint.star_mul_self _)]
  unfold groupVectorTrace
  change Real.rpow
    (Complex.re ⟪(deltaIdentity : GroupHilbert Γ),
      ContinuousLinearMap.adjoint (groupAlgebraOp f) (groupAlgebraOp f deltaIdentity)⟫_ℂ)
    (1/2) = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  change Real.rpow (Complex.re ((↑(‖groupAlgebraOp f deltaIdentity‖ : ℝ) : ℂ) ^ (2:ℕ))) (1/2) = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  change (‖groupAlgebraOp f deltaIdentity‖ ^ 2) ^ ((1:ℝ)/2) = _
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Fourier coefficient action of the actual group symbol on finite support. -/
def fourierCoefficients {Γ : Type*} (m : Γ → ℂ) (f : Γ →₀ ℂ) : Γ →₀ ℂ :=
  f.sum (fun g c => Finsupp.single g (m g * c))


lemma fourierCoefficients_apply {Γ : Type*} (m : Γ → ℂ) (f : Γ →₀ ℂ) (t : Γ) :
    fourierCoefficients m f t = m t * f t := by
  classical
  unfold fourierCoefficients Finsupp.sum
  rw [Finsupp.finsetSum_apply]
  by_cases ht : t ∈ f.support
  · rw [Finset.sum_eq_single_of_mem t ht]
    · simp
    · intro b hb hbt
      exact Finsupp.single_eq_of_ne' hbt
  · rw [Finsupp.notMem_support_iff.mp ht, mul_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hbt : b ≠ t := fun heq => ht (heq ▸ hb)
    exact Finsupp.single_eq_of_ne' hbt


lemma fourier_groupCoreLp_two_isometric {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (m : Γ → ℂ) (hm : ∀ g, ‖m g‖ = 1) (f : Γ →₀ ℂ) :
    groupCoreLp 2 (fourierCoefficients m f) = groupCoreLp 2 f := by
  rw [groupCoreLp_two, groupCoreLp_two]
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  congr 1
  apply tsum_congr
  intro t
  simp [groupAlgebraOp_deltaIdentity, fourierCoefficients_apply, norm_mul, hm]


end
end R587
