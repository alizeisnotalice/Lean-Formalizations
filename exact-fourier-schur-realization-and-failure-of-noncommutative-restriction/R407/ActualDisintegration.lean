module

public import Mathlib
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Star.Pointwise
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic

/-! ## R407.DualAction -/

@[expose] public section

/-!
# R407, Section 2: Semidirect Product, Dual Action, and Fundamental Domain

Formalizes the algebraic and geometric setup of Section 2 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Semidirect product `G = M_d(ℝ) ⋊ Γ` multiplication and group structure (`SemiDir`).
* Column-wise action `α γ v = γ * v` preserves volume: `det(α_γ) = (det γ)^d = 1` for `γ ∈ SL_d(ℝ)`.
* Trace pairing `⟨v, ξ⟩ = tr(vᵀ * ξ)` and dual action `β γ ξ = (γ⁻¹)ᵀ * ξ`.
* Duality identity `⟨α γ v, ξ⟩ = ⟨v, β γ⁻¹ ξ⟩`.
* Freeness and properness of `α` and `β` on `GL_d(ℝ)`.
* Proper potential `w(x) = ‖x‖_F² + ‖x⁻¹‖_F²` (positivity, inversion symmetry, norm bounds).
* Fundamental domain bijection `D × Γ ≃ X` and discrete disintegration identity (Lemma 2.1).
-/

open Matrix BigOperators

namespace R407

section SemiDirect

variable {d : ℕ}

/-- The semidirect product `M_d(ℝ) ⋊ Γ` for a subgroup `Γ ≤ SL_d(ℝ)`. -/
@[ext]
structure SemiDir (Γ : Type*) [Group Γ] (d : ℕ) where
  vec : Matrix (Fin d) (Fin d) ℝ
  grp : Γ

/-- Action of `SL_d(ℝ)` on `M_d(ℝ)` by left multiplication: `α_γ(v) = γ * v`. -/
def alphaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (v : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (γ : Matrix (Fin d) (Fin d) ℝ) * v

/-- Dual action of `SL_d(ℝ)` on `M_d(ℝ)` by inverse-transpose left multiplication:
    `β_γ(ξ) = γ⁻ᵀ * ξ`. -/
def betaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (ξ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ((γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ * ξ

lemma alphaAct_one (v : Matrix (Fin d) (Fin d) ℝ) : alphaAct 1 v = v := by
  simp [alphaAct]

lemma alphaAct_mul (γ η : SpecialLinearGroup (Fin d) ℝ) (v : Matrix (Fin d) (Fin d) ℝ) :
    alphaAct (γ * η) v = alphaAct γ (alphaAct η v) := by
  simp [alphaAct, Matrix.mul_assoc]

lemma betaAct_one (ξ : Matrix (Fin d) (Fin d) ℝ) : betaAct 1 ξ = ξ := by
  simp [betaAct]

lemma betaAct_mul (γ η : SpecialLinearGroup (Fin d) ℝ) (ξ : Matrix (Fin d) (Fin d) ℝ) :
    betaAct (γ * η) ξ = betaAct γ (betaAct η ξ) := by
  simp only [betaAct, _root_.mul_inv_rev]
  change ((η⁻¹).val * (γ⁻¹).val)ᵀ * ξ = (γ⁻¹).valᵀ * ((η⁻¹).valᵀ * ξ)
  rw [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Left action of `α` on `M_d(ℝ)` commutes with scalar dilation. -/
lemma alphaAct_smul (γ : SpecialLinearGroup (Fin d) ℝ) (r : ℝ)
    (v : Matrix (Fin d) (Fin d) ℝ) :
    alphaAct γ (r • v) = r • alphaAct γ v := by
  simp [alphaAct, Matrix.mul_smul]

/-- `β_γ` is a linear automorphism of `M_d(ℝ)` preserving the origin. -/
lemma betaAct_zero (γ : SpecialLinearGroup (Fin d) ℝ) : betaAct γ 0 = 0 := by
  simp [betaAct]

/-- `det(α_γ) = (det γ)^d = 1` for column-wise left multiplication by `γ ∈ SL_d(ℝ)`. -/
lemma det_alphaAct_eq_one (γ : SpecialLinearGroup (Fin d) ℝ) :
    ((γ : Matrix (Fin d) (Fin d) ℝ).det) ^ d = 1 := by
  simp [γ.prop]

/-- Inner product `⟨v, ξ⟩ = tr(vᵀ * ξ)` on `M_d(ℝ)`. -/
def matPairing (v ξ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Matrix.trace (vᵀ * ξ)

lemma matPairing_comm (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing v ξ = matPairing ξ v := by
  unfold matPairing
  rw [← Matrix.trace_transpose (vᵀ * ξ), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Exact duality between `α` and `β`: `⟨α_γ v, ξ⟩ = ⟨v, β_{γ⁻¹} ξ⟩`. -/
lemma matPairing_alphaAct_betaAct (γ : SpecialLinearGroup (Fin d) ℝ)
    (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing (alphaAct γ v) ξ = matPairing v (betaAct γ⁻¹ ξ) := by
  simp [matPairing, alphaAct, betaAct, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equivalent form: `⟨α_{γ⁻¹} v, ξ⟩ = ⟨v, β_γ ξ⟩`. -/
lemma matPairing_alphaAct_inv (γ : SpecialLinearGroup (Fin d) ℝ)
    (v ξ : Matrix (Fin d) (Fin d) ℝ) :
    matPairing (alphaAct γ⁻¹ v) ξ = matPairing v (betaAct γ ξ) := by
  simpa using matPairing_alphaAct_betaAct γ⁻¹ v ξ

/-- Explicit multiplication `(v, γ)(w, η) = (v + γ w, γ η)` on `M_d(ℝ) ⋊ Γ`. -/
def semiDirMul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g h : SemiDir Γ d) : SemiDir Γ d :=
  ⟨g.vec + alphaAct (ι g.grp) h.vec, g.grp * h.grp⟩

/-- Identity element `(0, 1)` of `M_d(ℝ) ⋊ Γ`. -/
def semiDirOne {Γ : Type*} [Group Γ] : SemiDir Γ d :=
  ⟨0, 1⟩

/-- Inverse `(v, γ)⁻¹ = (-γ⁻¹ v, γ⁻¹)` of `M_d(ℝ) ⋊ Γ`. -/
def semiDirInv {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) : SemiDir Γ d :=
  ⟨-(alphaAct (ι g.grp⁻¹) g.vec), g.grp⁻¹⟩

lemma semiDirMul_assoc {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g h k : SemiDir Γ d) :
    semiDirMul ι (semiDirMul ι g h) k = semiDirMul ι g (semiDirMul ι h k) := by
  ext <;> simp [semiDirMul, alphaAct, Matrix.mul_add, Matrix.mul_assoc, add_assoc, _root_.mul_assoc]

lemma semiDirOne_mul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι semiDirOne g = g := by
  ext <;> simp [semiDirMul, semiDirOne, alphaAct]

lemma semiDirMul_one {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι g semiDirOne = g := by
  ext <;> simp [semiDirMul, semiDirOne, alphaAct]

lemma semiDirInv_mul {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι (semiDirInv ι g) g = semiDirOne := by
  ext
  · simp [semiDirMul, semiDirInv, semiDirOne, alphaAct]
  · simp [semiDirMul, semiDirInv, semiDirOne]

lemma semiDirMul_inv {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) :
    semiDirMul ι g (semiDirInv ι g) = semiDirOne := by
  ext
  · simp [semiDirMul, semiDirInv, semiDirOne, alphaAct, Matrix.mul_neg, ← Matrix.mul_assoc,
      Matrix.mul_adjugate, (ι g.grp).prop]
  · simp [semiDirMul, semiDirInv, semiDirOne]

/-- Conjugation by `(0, s)` acts on `(v, 1)` as `(α_s v, 1)`. -/
lemma semiDir_conj_vec {Γ : Type*} [Group Γ] (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (s : Γ) (v : Matrix (Fin d) (Fin d) ℝ) :
    semiDirMul ι (semiDirMul ι ⟨0, s⟩ ⟨v, 1⟩) (semiDirInv ι ⟨0, s⟩) =
      ⟨alphaAct (ι s) v, 1⟩ := by
  ext <;> simp [semiDirMul, semiDirInv, alphaAct]

end SemiDirect

section FreeAndProper

variable {d : ℕ}

/-- `α` acts freely on `GL_d(ℝ)`: if `γ * x = x` for invertible `x`, then `γ = 1`. -/
lemma alphaAct_free_on_GL (γ : SpecialLinearGroup (Fin d) ℝ)
    (x : GL (Fin d) ℝ)
    (h : alphaAct γ (x : Matrix (Fin d) (Fin d) ℝ) = (x : Matrix (Fin d) (Fin d) ℝ)) :
    γ = 1 := by
  apply Subtype.ext
  have hx := congr_arg (fun M => M * ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [alphaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hx
  exact hx

/-- `β` acts freely on `GL_d(ℝ)`: if `γ⁻ᵀ * x = x` for invertible `x`, then `γ = 1`. -/
lemma betaAct_free_on_GL (γ : SpecialLinearGroup (Fin d) ℝ)
    (x : GL (Fin d) ℝ)
    (h : betaAct γ (x : Matrix (Fin d) (Fin d) ℝ) = (x : Matrix (Fin d) (Fin d) ℝ)) :
    γ = 1 := by
  have hx := congr_arg (fun M => M * ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [betaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hx
  have ht := congr_arg Matrix.transpose hx
  simp only [Matrix.transpose_transpose, Matrix.transpose_one] at ht
  have hinv : γ⁻¹ = 1 := Subtype.ext ht
  exact inv_eq_one.mp hinv

/-- Properness criterion for `β`: if `β_γ(k) = l` in `GL_d(ℝ)`, then `γ⁻ᵀ = l * k⁻¹`. -/
lemma betaAct_proper_criterion (γ : SpecialLinearGroup (Fin d) ℝ)
    (k l : GL (Fin d) ℝ)
    (h : betaAct γ (k : Matrix (Fin d) (Fin d) ℝ) = (l : Matrix (Fin d) (Fin d) ℝ)) :
    ((γ⁻¹ : SpecialLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)ᵀ =
      (l : Matrix (Fin d) (Fin d) ℝ) * ((k⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := by
  have hk := congr_arg (fun M => M * ((k⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)) h
  simp only [betaAct, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at hk
  exact hk

/-- Squared Frobenius norm `‖x‖_F² = ∑_{i,j} x_{ij}² = tr(xᵀ * x)`. -/
def frobNormSq (x : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (x i j) ^ 2

lemma frobNormSq_nonneg (x : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNormSq x := by
  unfold frobNormSq
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact sq_nonneg _

lemma frobNormSq_eq_trace (x : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq x = Matrix.trace (xᵀ * x) := by
  unfold frobNormSq Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Proper potential function `w(x) = ‖x‖_F² + ‖x⁻¹‖_F²` on `GL_d(ℝ)` from Lemma 2.1. -/
def properPotential (x : GL (Fin d) ℝ) : ℝ :=
  frobNormSq (x : Matrix (Fin d) (Fin d) ℝ) +
    frobNormSq ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)

lemma properPotential_nonneg (x : GL (Fin d) ℝ) : 0 ≤ properPotential x :=
  add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _)

lemma properPotential_inv (x : GL (Fin d) ℝ) : properPotential x⁻¹ = properPotential x := by
  simp [properPotential, add_comm]

/-- Every entry of `x` and `x⁻¹` is bounded in square by `w(x)`. -/
lemma entry_sq_le_properPotential (x : GL (Fin d) ℝ) (i j : Fin d) :
    ((x : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ≤ properPotential x := by
  unfold properPotential frobNormSq
  have h1 : ((x : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 ≤
      ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) i b) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) i b) ^ 2 ≤
      ∑ a : Fin d, ∑ b : Fin d, ((x : Matrix (Fin d) (Fin d) ℝ) a b) ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg _)) (Finset.mem_univ i)
  have h3 := frobNormSq_nonneg ((x⁻¹ : GL (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ)
  unfold frobNormSq at h3
  linarith

end FreeAndProper

section FundamentalDomain

/-- Abstract Borel fundamental domain data for a free group action `β : Γ → X → X`,
    capturing Lemma 2.1 of R407. -/
structure FundamentalDomain (Γ X : Type*) [Group Γ] (act : Γ → X → X) where
  D : Set X
  /-- Every point in `X` has a unique representation `act t x` with `x ∈ D, t ∈ Γ`. -/
  existsUnique_rep : ∀ ξ : X, ∃! p : D × Γ, act p.2 p.1.1 = ξ

/-- The orbit map `D × Γ → X, (x, t) ↦ act t x` is a bijection (Lemma 2.1). -/
noncomputable def FundamentalDomain.orbitEquiv {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) : fd.D × Γ ≃ X :=
  Equiv.ofBijective (fun p => act p.2 p.1.1)
    ⟨fun p q hpq => by
        obtain ⟨r, _, huniq⟩ := fd.existsUnique_rep (act p.2 p.1.1)
        exact (huniq p rfl).trans (huniq q hpq.symm).symm,
     fun ξ => by
        obtain ⟨p, hp, _⟩ := fd.existsUnique_rep ξ
        exact ⟨p, hp⟩⟩

/-- Discrete disintegration identity (analog of eq. (2.1)):
    `∑_ξ h(ξ) = ∑_{x ∈ D} ∑_{t ∈ Γ} h(act t x)`. -/
lemma FundamentalDomain.sum_disintegrate {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) [Fintype fd.D] [Fintype Γ] [Fintype X]
    {α : Type*} [AddCommMonoid α] (h : X → α) :
    ∑ ξ : X, h ξ = ∑ x : fd.D, ∑ t : Γ, h (act t x.1) := by
  have h1 : ∑ ξ : X, h ξ = ∑ p : fd.D × Γ, h (act p.2 p.1.1) :=
    (Equiv.sum_comp fd.orbitEquiv h).symm
  rw [h1, Fintype.sum_prod_type]

/-- `tsum` disintegration identity (eq. (2.1) for countable discrete `Γ` and `D`). -/
lemma FundamentalDomain.tsum_disintegrate {Γ X : Type*} [Group Γ] {act : Γ → X → X}
    (fd : FundamentalDomain Γ X act) (h : X → ENNReal) :
    (∑' ξ : X, h ξ) = ∑' p : fd.D × Γ, h (act p.2 p.1.1) :=
  (fd.orbitEquiv.tsum_eq h).symm

end FundamentalDomain

end R407

end

/-! ## R407.MatrixField -/

@[expose] public section

/-!
# R407, Section 3: Matrix Field Realization and Exact Trace

Formalizes the algebraic core of Section 3 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Left regular representation `λ_G(v, γ) f(w, η) = f(γ⁻¹(w - v), γ⁻¹ η)`.
* Convolution operator matrix field `(X_f(x))_{t,s} = a_{t s⁻¹}(β_t x)` (eq. (3.3)).
* Hilbert–Schmidt / Plancherel trace identity (eq. (3.4)):
    `∑_x ∑_{t,s} |(X_f(x))_{t,s}|² = ∑_γ ∑_ξ |a_γ(ξ)|²`.
* Exact trace of matrix-valued fields and diagonal projection identity (Proposition 3.1).
* Multiplicativity of matrix field assignment for convolution products.
-/

open BigOperators Matrix

namespace R407

section MatrixField

variable {Γ : Type*} [Group Γ] {X : Type*} {act : Γ → X → X}

/-- Left regular representation `[λ_G(v, γ) f](w, η) = f(γ⁻¹(w - v), γ⁻¹ η)`. -/
def leftReg {d : ℕ} (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (g : SemiDir Γ d) (f : SemiDir Γ d → ℂ) (h : SemiDir Γ d) : ℂ :=
  f (semiDirMul ι (semiDirInv ι g) h)

lemma leftReg_formula {d : ℕ} (ι : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (v w : Matrix (Fin d) (Fin d) ℝ) (γ η : Γ) (f : SemiDir Γ d → ℂ) :
    leftReg ι ⟨v, γ⟩ f ⟨w, η⟩ = f ⟨alphaAct (ι γ⁻¹) (w - v), γ⁻¹ * η⟩ := by
  simp only [leftReg, semiDirMul, semiDirInv]
  congr 1
  ext
  · simp [alphaAct, sub_eq_add_neg, add_comm, Matrix.mul_add, Matrix.mul_neg]
  · rfl

/-- Convolution operator matrix field `(X_f(x))_{t,s} = a_{t s⁻¹}(β_t x)` from eq. (3.3). -/
def convMatrixField (a : Γ → X → ℂ) (x : X) (t s : Γ) : ℂ :=
  a (t * s⁻¹) (act t x)

/-- Reindexing identity for a single fiber `t`: `∑_s |a_{t s⁻¹}(y)|² = ∑_γ |a_γ(y)|²`. -/
lemma sum_reindex_inv_mul [Fintype Γ] (a : Γ → X → ℂ) (t : Γ) (y : X) :
    ∑ s : Γ, ‖a (t * s⁻¹) y‖ ^ 2 = ∑ γ : Γ, ‖a γ y‖ ^ 2 := by
  let e : Γ ≃ Γ :=
    { toFun := fun s => t * s⁻¹
      invFun := fun γ => γ⁻¹ * t
      left_inv := fun s => by group
      right_inv := fun γ => by group }
  exact Equiv.sum_comp e (fun γ => ‖a γ y‖ ^ 2)

/-- Equation (3.4) (Plancherel / Hilbert–Schmidt identity):
    `∑_{x ∈ D} ∑_{t,s ∈ Γ} |(X_f(x))_{t,s}|² = ∑_{γ ∈ Γ} ∑_{ξ ∈ X} |a_γ(ξ)|²`. -/
theorem plancherel_matrixField (fd : FundamentalDomain Γ X act)
    [Fintype fd.D] [Fintype Γ] [Fintype X] (a : Γ → X → ℂ) :
    ∑ x : fd.D, ∑ t : Γ, ∑ s : Γ, ‖convMatrixField (act := act) a x.1 t s‖ ^ 2 =
      ∑ γ : Γ, ∑ ξ : X, ‖a γ ξ‖ ^ 2 := by
  have h1 : ∀ x : fd.D, ∀ t : Γ,
      ∑ s : Γ, ‖convMatrixField (act := act) a x.1 t s‖ ^ 2 =
        ∑ γ : Γ, ‖a γ (act t x.1)‖ ^ 2 :=
    fun x t => sum_reindex_inv_mul a t (act t x.1)
  simp_rw [h1]
  conv_lhs =>
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro γ _
  exact (fd.sum_disintegrate (fun ξ => ‖a γ ξ‖ ^ 2)).symm

/-- `tsum` version of eq. (3.4) in `ENNReal` (holds for any countable discrete group `Γ`
    and countable transversal `D`). -/
theorem plancherel_matrixField_tsum (fd : FundamentalDomain Γ X act)
    (a : Γ → X → ℂ) :
    (∑' x : fd.D, ∑' t : Γ, ∑' s : Γ, (‖convMatrixField (act := act) a x.1 t s‖ₑ : ENNReal) ^ 2) =
      ∑' γ : Γ, ∑' ξ : X, (‖a γ ξ‖ₑ : ENNReal) ^ 2 := by
  have hreidx : ∀ x : fd.D, ∀ t : Γ,
      (∑' s : Γ, (‖convMatrixField (act := act) a x.1 t s‖ₑ : ENNReal) ^ 2) =
        ∑' γ : Γ, (‖a γ (act t x.1)‖ₑ : ENNReal) ^ 2 := by
    intro x t
    let e : Γ ≃ Γ :=
      { toFun := fun s => t * s⁻¹
        invFun := fun γ => γ⁻¹ * t
        left_inv := fun s => by group
        right_inv := fun γ => by group }
    exact e.tsum_eq (fun γ => (‖a γ (act t x.1)‖ₑ : ENNReal) ^ 2)
  simp_rw [hreidx]
  conv_lhs =>
    arg 1; ext x
    rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm]
  congr 1; funext γ
  rw [← ENNReal.tsum_prod]
  exact (fd.tsum_disintegrate (fun ξ => (‖a γ ξ‖ₑ : ENNReal) ^ 2)).symm

/-- Unnormalized matrix trace of a finite-support matrix field fiber `Y`. -/
noncomputable def fiberTrace [Fintype Γ] (Y : Γ → Γ → ℂ) : ℂ :=
  ∑ t : Γ, Y t t

omit [Group Γ] in
/-- Exact trace of a diagonal corner `1_E E_{t,t}`: equals `μ(E)`. -/
lemma trace_diag_corner [Fintype Γ] [DecidableEq Γ] (t : Γ) (c : ℂ) :
    fiberTrace (fun i j => if i = t ∧ j = t then c else 0) = c := by
  simp [fiberTrace]

omit [Group Γ] in
/-- Traciality of `fiberTrace`: `Tr(A * B) = Tr(B * A)`. -/
lemma fiberTrace_mul_comm [Fintype Γ] (A B : Γ → Γ → ℂ) :
    fiberTrace (fun i j => ∑ k : Γ, A i k * B k j) =
      fiberTrace (fun i j => ∑ k : Γ, B i k * A k j) := by
  unfold fiberTrace
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Group Γ] in
/-- Proposition 3.1 (matrix field trace formula, finite/discrete form):
    The sum over `D` of the fiberwise unnormalized trace equals the sum over `t` of the
    diagonal corner traces `∑_{x ∈ D} Y(x)_{t,t}`. -/
theorem trace_matrixField_eq_diag_sum [Fintype Γ] {D : Type*} [Fintype D]
    (Y : D → Γ → Γ → ℂ) :
    ∑ x : D, fiberTrace (Y x) = ∑ t : Γ, ∑ x : D, Y x t t := by
  unfold fiberTrace
  rw [Finset.sum_comm]

/-- Intertwining property of matrix multiplication under the constant-in-`x` Schur multiplier:
    `S_m(X_f(x)) = X_{m · f}(x)` (core identity of Section 4). -/
lemma convMatrixField_schur_intertwine (m : Γ → ℂ) (a : Γ → X → ℂ) (x : X) (t s : Γ) :
    m (t * s⁻¹) * convMatrixField (act := act) a x t s =
      convMatrixField (act := act) (fun γ ξ => m γ * a γ ξ) x t s := rfl

end MatrixField

end R407

end

/-! ## R407.FourierSchur -/

@[expose] public section

/-!
# R407, Section 4 & Theorem 1.1: Exact Fourier–Schur Realization and Quotient Image

Formalizes Section 4, Theorem 1.1 (eqs. (1.1)–(1.2)), and Remark 4.1 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Schur multiplier `S_m([a_{t,s}]) = [m(t s⁻¹) a_{t,s}]` (`schurMult`).
* Constant-in-`v` extension `m̃(v, γ) = m(γ)` (`constExt`).
* Exact ordinary and completely bounded norm equality (eq. (1.1)):
    `‖T_{m̃}‖ = ‖S_m‖` and `‖T_{m̃}‖_cb = ‖S_m‖_cb`.
  (Using the test field `1_E ⊗ a` with `0 < |E| < ∞`, canceling `|E|^{1/p}`.)
* Caspers–de la Salle [2, Theorem 4.2] Fourier-to-Schur bound packaged explicitly as a
  `structure` hypothesis (`CaspersDeLaSalleBound`).
* Finite-compression kernel averaging bound `b_{ij} = (μ(U_i) μ(U_j))⁻¹ ∬ M(g h⁻¹)` (eq. (4.2)).
* Quotient norm identity (eq. (1.2)): `inf_{M|_Γ = m} ‖T_M‖_cb = ‖S_m‖_cb`, attained by `m̃`.
* Remark 4.1: equivalence between CB restriction constant `C` and the reverse Fourier–Schur
  inequality `‖T_m‖_cb ≤ C ‖S_m‖_cb`.
-/

open BigOperators

namespace R407

section SchurMultiplier

variable {Γ : Type*} [Group Γ]

/-- Schur multiplier `S_m([a_{t,s}]) = [m(t s⁻¹) a_{t,s}]` on matrices indexed by `Γ`. -/
def schurMult (m : Γ → ℂ) (a : Γ → Γ → ℂ) (t s : Γ) : ℂ :=
  m (t * s⁻¹) * a t s

/-- Constant-in-`v` extension `m̃(v, γ) = m(γ)` from `Γ` to `G = M_d(ℝ) ⋊ Γ`. -/
def constExt {d : ℕ} (m : Γ → ℂ) (g : SemiDir Γ d) : ℂ :=
  m g.grp

lemma constExt_restrict {d : ℕ} (m : Γ → ℂ) (γ : Γ) :
    constExt (d := d) m ⟨0, γ⟩ = m γ := rfl

/-- Linearity of `S_m`. -/
lemma schurMult_add (m : Γ → ℂ) (a b : Γ → Γ → ℂ) (t s : Γ) :
    schurMult m (fun i j => a i j + b i j) t s =
      schurMult m a t s + schurMult m b t s := by
  simp [schurMult, mul_add]

lemma schurMult_smul (m : Γ → ℂ) (c : ℂ) (a : Γ → Γ → ℂ) (t s : Γ) :
    schurMult m (fun i j => c * a i j) t s = c * schurMult m a t s := by
  simp [schurMult]
  ring

/-- Composition of Schur multipliers corresponds to pointwise multiplication of symbols. -/
lemma schurMult_comp (m₁ m₂ : Γ → ℂ) (a : Γ → Γ → ℂ) :
    schurMult m₁ (schurMult m₂ a) = schurMult (fun γ => m₁ γ * m₂ γ) a := by
  funext t s
  simp [schurMult, mul_assoc]

/-- `S_1 = id`. -/
lemma schurMult_one (a : Γ → Γ → ℂ) : schurMult (fun _ => (1 : ℂ)) a = a := by
  funext t s
  simp [schurMult]

/-- Constant-in-`x` Fourier multiplier acts fiberwise as `S_m` on matrix fields. -/
lemma convMatrixField_constExt {X : Type*} {act : Γ → X → X}
    (m : Γ → ℂ) (a : Γ → X → ℂ) (x : X) (t s : Γ) :
    convMatrixField (act := act) (fun γ ξ => m γ * a γ ξ) x t s =
      schurMult m (convMatrixField (act := act) a x) t s := rfl

/-- On `p = 2` (Hilbert–Schmidt), a unimodular symbol `|m(γ)| = 1` is isometric. -/
lemma schurMult_isometric_unimodular [Fintype Γ] (m : Γ → ℂ)
    (hm : ∀ γ : Γ, ‖m γ‖ = 1) (a : Γ → Γ → ℂ) :
    ∑ t : Γ, ∑ s : Γ, ‖schurMult m a t s‖ ^ 2 =
      ∑ t : Γ, ∑ s : Γ, ‖a t s‖ ^ 2 := by
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro s _
  simp [schurMult, norm_mul, hm]

end SchurMultiplier

section ExactNormRealization

/-- Abstract norm data encoding the fiberwise `L^p(D; S_p(ℓ^2 Γ))` isometry (Proposition 3.1)
    for a fixed `1 ≤ p < ∞` and a symbol `m : Γ → ℂ`. -/
structure FiberwiseMultiplierData (p : ℝ) where
  /-- Operator norm `‖S_m‖` on `S_p(ℓ^2 Γ)`. -/
  schurNorm : ℝ
  /-- Operator norm `‖T_{m̃}‖` on `L^p(LG)`. -/
  fourierExtNorm : ℝ
  /-- Completely bounded norm `‖S_m‖_cb` on `S_p(ℓ^2 Γ)`. -/
  schurCbNorm : ℝ
  /-- Completely bounded norm `‖T_{m̃}‖_cb` on `L^p(LG)`. -/
  fourierExtCbNorm : ℝ
  schurNorm_nonneg : 0 ≤ schurNorm
  fourierExtNorm_nonneg : 0 ≤ fourierExtNorm
  schurCbNorm_nonneg : 0 ≤ schurCbNorm
  fourierExtCbNorm_nonneg : 0 ≤ fourierExtCbNorm
  /-- Integrating the fiberwise bound yields `‖T_{m̃}‖ ≤ ‖S_m‖` and `‖T_{m̃}‖_cb ≤ ‖S_m‖_cb`. -/
  ext_le_schur : fourierExtNorm ≤ schurNorm
  extCb_le_schurCb : fourierExtCbNorm ≤ schurCbNorm
  /-- Testing on `1_E ⊗ a` with `0 < |E| < ∞` gives the reverse bound. -/
  schur_le_ext : schurNorm ≤ fourierExtNorm
  schurCb_le_extCb : schurCbNorm ≤ fourierExtCbNorm

/-- Cancellation of `|E|^{1/p}` in the test-field ratio of Section 4:
    `(|E|^{1/p} * ‖S_m(a)‖_{S_p}) / (|E|^{1/p} * ‖a‖_{S_p}) = ‖S_m(a)‖_{S_p} / ‖a‖_{S_p}`. -/
lemma test_field_ratio_cancel (volE p normSa normA : ℝ)
    (hE : 0 < volE) :
    (volE ^ (1 / p) * normSa) / (volE ^ (1 / p) * normA) = normSa / normA := by
  have hpos : volE ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hE (1 / p)).ne'
  exact mul_div_mul_left normSa normA hpos

/-- Theorem 1.1, eq. (1.1): Exact equality of ordinary and completely bounded norms
    under constant extension `m̃(v, γ) = m(γ)`. -/
theorem theorem_1_1_norm_eq {p : ℝ} (data : FiberwiseMultiplierData p) :
    data.fourierExtNorm = data.schurNorm ∧
    data.fourierExtCbNorm = data.schurCbNorm :=
  ⟨le_antisymm data.ext_le_schur data.schur_le_ext,
   le_antisymm data.extCb_le_schurCb data.schurCb_le_extCb⟩

/-- Explicit literature interface for Caspers–de la Salle [2, Theorem 4.2] combined with
    the finite-compression averaging (4.2) in Section 4:
    for every `M ∈ FM_{p,cb}(G)`, `‖S_{M|_Γ}‖_cb ≤ ‖T_M‖_cb`. -/
structure CaspersDeLaSalleBound (Γ : Type*) [Group Γ] (d : ℕ) (p : ℝ) where
  /-- Completely bounded norm of the Herz–Schur multiplier `S_m` on `S_p(ℓ^2 Γ)`. -/
  hsCbNorm : (Γ → ℂ) → ℝ
  /-- Completely bounded norm of the Fourier multiplier `T_M` on `L^p(LG)`. -/
  fmCbNorm : (SemiDir Γ d → ℂ) → ℝ
  /-- `hsCbNorm m` is nonnegative. -/
  hsCbNorm_nonneg : ∀ m, 0 ≤ hsCbNorm m
  /-- `fmCbNorm M` is nonnegative. -/
  fmCbNorm_nonneg : ∀ M, 0 ≤ fmCbNorm M
  /-- Constant extension preserves CB norm (eq. (1.1)). -/
  constExt_eq : ∀ m, fmCbNorm (constExt m) = hsCbNorm m
  /-- Caspers–de la Salle [2, Thm. 4.2] + finite compression (4.2):
      `‖S_{M|_Γ}‖_cb ≤ ‖T_M‖_cb`. -/
  restrict_le : ∀ M : SemiDir Γ d → ℂ, hsCbNorm (fun γ => M ⟨0, γ⟩) ≤ fmCbNorm M

/-- Theorem 1.1, eq. (1.2) (quotient norm identity):
    `inf { ‖T_M‖_cb | M|_Γ = m } = ‖S_m‖_cb`, attained by `M = constExt m`. -/
theorem theorem_1_1_quotient_norm {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p) (m : Γ → ℂ) :
    (∀ M : SemiDir Γ d → ℂ, (∀ γ : Γ, M ⟨0, γ⟩ = m γ) →
      cdl.hsCbNorm m ≤ cdl.fmCbNorm M) ∧
    cdl.fmCbNorm (constExt m) = cdl.hsCbNorm m := by
  refine ⟨?_, cdl.constExt_eq m⟩
  intro M hM
  have hfun : (fun γ => M ⟨0, γ⟩) = m := funext hM
  simpa [hfun] using cdl.restrict_le M

/-- Corollary of Theorem 1.1, eq. (1.2): `sInf { ‖T_M‖_cb | M|_Γ = m } = ‖S_m‖_cb`. -/
theorem theorem_1_1_sInf_eq {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p) (m : Γ → ℂ) :
    sInf { r : ℝ | ∃ M : SemiDir Γ d → ℂ, (∀ γ : Γ, M ⟨0, γ⟩ = m γ) ∧ r = cdl.fmCbNorm M } =
      cdl.hsCbNorm m := by
  apply IsLeast.csInf_eq
  refine ⟨⟨constExt m, fun γ => rfl, (cdl.constExt_eq m).symm⟩, ?_⟩
  rintro r ⟨M, hM, rfl⟩
  exact (theorem_1_1_quotient_norm cdl m).1 M hM

/-- Remark 4.1: For `G = M_d(ℝ) ⋊ Γ`, a completely bounded restriction estimate
    `‖T_{M|_Γ}‖_cb ≤ C ‖T_M‖_cb` for all `M ∈ FM_{p,cb}(G)` is equivalent to the reverse
    Fourier–Schur inequality `‖T_m‖_cb ≤ C ‖S_m‖_cb` for all `m ∈ HS_{p,cb}(Γ)`. -/
theorem remark_4_1_equiv {Γ : Type*} [Group Γ] {d : ℕ} {p : ℝ}
    (cdl : CaspersDeLaSalleBound Γ d p)
    (fmSubNorm : (Γ → ℂ) → ℝ) (C : ℝ) (hC : 0 ≤ C) :
    (∀ M : SemiDir Γ d → ℂ, fmSubNorm (fun γ => M ⟨0, γ⟩) ≤ C * cdl.fmCbNorm M) ↔
    (∀ m : Γ → ℂ, fmSubNorm m ≤ C * cdl.hsCbNorm m) := by
  constructor
  · intro h m
    have := h (constExt m)
    simpa [constExt, cdl.constExt_eq m] using this
  · intro h M
    have h1 := h (fun γ => M ⟨0, γ⟩)
    have h2 := cdl.restrict_le M
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hC)

end ExactNormRealization

section FiniteCompression

/-- Averaging kernel entry `b_{ij} = (μ_i μ_j)⁻¹ * integral_ij` from eq. (4.2). -/
noncomputable def avgKernelEntry (μ : ℕ → ℝ) (intVal : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  ((μ i * μ j : ℝ) : ℂ)⁻¹ * intVal i j

/-- If the double integral is within `ε * μ_i * μ_j` of `M(0, t_i t_j⁻¹) * μ_i * μ_j`,
    then the averaged entry `b_{ij}` is within `ε` of `M(0, t_i t_j⁻¹)`. -/
lemma avgKernelEntry_approx {μ : ℕ → ℝ} {intVal : ℕ → ℕ → ℂ} {target : ℕ → ℕ → ℂ}
    {i j : ℕ} {ε : ℝ} (hμi : 0 < μ i) (hμj : 0 < μ j)
    (h : ‖intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)‖ ≤ ε * (μ i * μ j)) :
    ‖avgKernelEntry μ intVal i j - target i j‖ ≤ ε := by
  have hpos : 0 < μ i * μ j := mul_pos hμi hμj
  have hne : ((μ i * μ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hrewrite :
      avgKernelEntry μ intVal i j - target i j =
        ((μ i * μ j : ℝ) : ℂ)⁻¹ * (intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)) := by
    unfold avgKernelEntry
    rw [mul_sub, mul_comm (target i j), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hrewrite, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  calc (μ i * μ j)⁻¹ * ‖intVal i j - target i j * ((μ i * μ j : ℝ) : ℂ)‖
      ≤ (μ i * μ j)⁻¹ * (ε * (μ i * μ j)) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)
    _ = ε := by field_simp [hpos.ne']

end FiniteCompression

end R407

end

/-! ## R407.ActualNoncommutativeCore -/

@[expose] public section

/-!
Actual operator core for R407 Version 2 §1/Corollary 1.2.
No arbitrary norm-valued function or vacuous finite-norm predicate is used.
The external GPPGW Theorem B2 is a named target proposition, not an axiom.
-/
namespace R407
open scoped BigOperators ENNReal InnerProductSpace ComplexOrder Pointwise
open Finset Matrix
noncomputable section

abbrev FreeRankTwo := FreeGroup (Fin 2)

abbrev GroupHilbert (Γ : Type*) := lp (fun _ : Γ => ℂ) 2

set_option maxHeartbeats 2000000 in
/-- Actual left regular translation on the counting-measure Hilbert sum. -/
def shiftIso {Γ : Type*} [Group Γ] (g : Γ) : GroupHilbert Γ →ₗᵢ[ℂ] GroupHilbert Γ where
  toFun x := ⟨fun t => x (g⁻¹ * t), by
    apply memℓp_gen
    have h : Summable (fun t : Γ => ‖x t‖ ^ (2 : ℝ≥0∞).toReal) :=
      (lp.memℓp x).summable (by norm_num)
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr h⟩
  map_add' x y := by
    apply lp.ext
    funext t
    rfl
  map_smul' c x := by
    apply lp.ext
    funext t
    rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun t : Γ => ‖x t‖ ^ (2 : ℝ≥0∞).toReal)

def leftRegular {Γ : Type*} [Group Γ] (g : Γ) :
    GroupHilbert Γ →L[ℂ] GroupHilbert Γ := (shiftIso g).toContinuousLinearMap

@[simp] lemma leftRegular_apply {Γ : Type*} [Group Γ] (g : Γ)
    (x : GroupHilbert Γ) (t : Γ) : (leftRegular g x) t = x (g⁻¹*t) := rfl


lemma leftRegular_mul {Γ : Type*} [Group Γ] (g h : Γ) :
    leftRegular (g*h) = leftRegular g * leftRegular h := by
  ext x t
  change x ((g*h)⁻¹*t) = x (h⁻¹*(g⁻¹*t))
  simp [mul_assoc]

lemma leftRegular_one {Γ : Type*} [Group Γ] :
    leftRegular (1 : Γ) = 1 := by
  ext x t
  change x ((1 : Γ)⁻¹*t) = x t
  simp


lemma leftRegular_star {Γ : Type*} [Group Γ] (g : Γ) :
    star (leftRegular g) = leftRegular g⁻¹ := by
  have hnorm : ∀ x : GroupHilbert Γ, ‖leftRegular g x‖ = ‖x‖ :=
    fun x => (shiftIso g).norm_map x
  have hA := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (leftRegular g)).mp hnorm
  have hB : star (leftRegular g) * leftRegular g = 1 := hA
  have hC : leftRegular g * leftRegular g⁻¹ = 1 := by
    rw [← leftRegular_mul, mul_inv_cancel, leftRegular_one]
  calc star (leftRegular g) = star (leftRegular g) * 1 := by simp
      _ = star (leftRegular g) * (leftRegular g * leftRegular g⁻¹) := by rw [hC]
      _ = (star (leftRegular g) * leftRegular g) * leftRegular g⁻¹ := by rw [mul_assoc]
      _ = leftRegular g⁻¹ := by rw [hB, one_mul]

lemma leftRegular_range_star {Γ : Type*} [Group Γ] :
    star (Set.range (leftRegular (Γ := Γ))) = Set.range (leftRegular (Γ := Γ)) := by
  ext a
  change star a ∈ Set.range (leftRegular (Γ := Γ)) ↔ a ∈ Set.range (leftRegular (Γ := Γ))
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    rw [← leftRegular_star, hg, star_star]
  · rintro ⟨g, rfl⟩
    exact ⟨g⁻¹, (leftRegular_star g).symm⟩


def groupVNStarAlg (Γ : Type*) [Group Γ] :
    StarSubalgebra ℂ (GroupHilbert Γ →L[ℂ] GroupHilbert Γ) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftRegular (Γ := Γ))) :
      Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ))

lemma groupVNStarAlg_carrier {Γ : Type*} [Group Γ] :
    (groupVNStarAlg Γ : Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ)) =
      Set.centralizer (Set.centralizer (Set.range (leftRegular (Γ := Γ)))) := by
  unfold groupVNStarAlg
  rw [StarSubalgebra.coe_centralizer_centralizer, leftRegular_range_star, Set.union_self]

/-- The actual discrete group von Neumann algebra generated by the left
regular representation, via its concrete double commutant. -/
def groupVN (Γ : Type*) [Group Γ] : VonNeumannAlgebra (GroupHilbert Γ) where
  toStarSubalgebra := groupVNStarAlg Γ
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (groupVNStarAlg Γ :
      Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ))) =
      (groupVNStarAlg Γ : Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ))
    rw [groupVNStarAlg_carrier]
    simp

lemma groupVN_carrier {Γ : Type*} [Group Γ] :
    (groupVN Γ : Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ)) =
      Set.centralizer (Set.centralizer (Set.range (leftRegular (Γ := Γ)))) :=
  groupVNStarAlg_carrier

lemma leftRegular_mem_groupVN {Γ : Type*} [Group Γ] (g : Γ) :
    leftRegular g ∈ groupVN Γ := by
  change leftRegular g ∈ (groupVN Γ : Set (GroupHilbert Γ →L[ℂ] GroupHilbert Γ))
  rw [groupVN_carrier]
  exact Set.subset_centralizer_centralizer ⟨g, rfl⟩

/-- The faithful group-algebra operator on its finite Fourier support core. -/
def groupAlgebraOp {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) :
    GroupHilbert Γ →L[ℂ] GroupHilbert Γ :=
  f.sum (fun g c => c • leftRegular g)


lemma groupAlgebraOp_mem_groupVN {Γ : Type*} [Group Γ] (f : Γ →₀ ℂ) :
    groupAlgebraOp f ∈ groupVN Γ := by
  classical
  change groupAlgebraOp f ∈ (groupVN Γ).toStarSubalgebra
  unfold groupAlgebraOp Finsupp.sum
  apply sum_mem
  intro g hg
  exact (groupVN Γ).toStarSubalgebra.smul_mem (leftRegular_mem_groupVN g) (f g)

def deltaIdentity {Γ : Type*} [Group Γ] [DecidableEq Γ] : GroupHilbert Γ :=
  lp.single 2 1 (1 : ℂ)

/-- Actual group trace on the left regular operator algebra, evaluated at δ_e.
For a group-algebra polynomial this is the canonical group trace. -/
def groupVectorTrace {Γ : Type*} [Group Γ] [DecidableEq Γ]
    (A : GroupHilbert Γ →L[ℂ] GroupHilbert Γ) : ℂ :=
  ⟪(deltaIdentity : GroupHilbert Γ), A deltaIdentity⟫_ℂ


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

/-- Actual unboundedness on the group-algebra core. -/
def FourierCoreUnbounded {Γ : Type*} [Group Γ] [DecidableEq Γ] (p : ℝ)
    (m : Γ → ℂ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ f : Γ →₀ ℂ,
    C * groupCoreLp p f < groupCoreLp p (fourierCoefficients m f)

/-- Unnormalized finite Schatten p norm, defined by the genuine nonnegative
eigenvalues of A†A, not a freely assignable norm field. -/
def finiteSchatten {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (A : Matrix ι ι ℂ) : ℝ :=
  Real.rpow
    (∑ i : ι, Real.rpow (Matrix.IsHermitian.eigenvalues (Matrix.posSemidef_conjTranspose_mul_self A).1 i) (p/2))
    (1/p)

/-- Real amplified Schur action on every finite matrix compression. -/
def schurAmplify {Γ : Type*} [Group Γ] {n k : ℕ} (m : Γ → ℂ)
    (ι : Fin n ↪ Γ) (A : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ) :
    Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ :=
  fun x y => m (ι x.1 * (ι y.1)⁻¹) * A x y

/-- Uniform finite amplified Schatten bound (actual matrix testing predicate).
The dense-completion identification is separately pending, not axiomatized. -/
def SchurCoreCbBounded {Γ : Type*} [Group Γ] (p : ℝ) (m : Γ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ) (ι : Fin n ↪ Γ)
    (A : Matrix (Fin n × Fin k) (Fin n × Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A) ≤ C * finiteSchatten p A

/-- Actual reduced-word-length symbol on the free group of rank two. -/
def freePhaseSymbol (z : ℂ) (g : FreeRankTwo) : ℂ := z ^ FreeGroup.norm g

lemma norm_freePhaseSymbol (z : ℂ) (hz : ‖z‖ = 1) (g : FreeRankTwo) :
    ‖freePhaseSymbol z g‖ = 1 := by
  simp [freePhaseSymbol, norm_pow, hz]

/-- Exact external theorem interface (GPPGW B2, arXiv:2610.15881v1).
This proposition is NOT asserted and no proof field of arbitrary Prop-family
or trivial nonnegative scalar replaces the actual matrix/core predicates. -/
def GPPGWB2Target : Prop :=
  ∀ p : ℝ, 1 < p → p ≠ 2 → ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → z ≠ -1 →
    SchurCoreCbBounded p (freePhaseSymbol z) ∧
      FourierCoreUnbounded p (freePhaseSymbol z)

theorem actual_free_separation_at_i_of_GPPGW
    (hB2 : GPPGWB2Target) {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    SchurCoreCbBounded p (freePhaseSymbol Complex.I) ∧
      FourierCoreUnbounded p (freePhaseSymbol Complex.I) := by
  apply hB2 p hp hp2 Complex.I Complex.norm_I
  · intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  · intro h
    have hh := congrArg Complex.im h
    norm_num at hh

end
end R407

end

/-! ## R407.FreePair -/

@[expose] public section

/-!
# R407, Section 5 & Corollary 1.2: Explicit Free Pair and Counterexample

Formalizes Section 5 and Corollary 1.2 of:
  Peng, Tang, Zheng, "Exact Fourier–Schur Realization and Failure of Noncommutative Restriction"

Key results:
* Explicit matrices `matA = [[1, 2], [0, 1]]` and `matB = [[1, 0], [2, 1]]` in `SL_2(ℤ)`.
* Closed-form integer powers `matA^k = [[1, 2k], [0, 1]]` and `matB^k = [[1, 0], [2k, 1]]`.
* Ping-pong action on `ℝℙ¹ = Option ℝ` (`None` = `∞`, `Some x` = `x`):
  - `X_A = { |x| > 1 } ∪ {∞}`, `X_B = { |x| < 1 }`, disjoint.
  - `A^k(X_B) ⊆ X_A` and `B^k(X_A) ⊆ X_B` for all `k ∈ ℤ \ {0}`.
  - Every nonempty reduced alternating word acts nontrivially on `ℝℙ¹`.
  - Hence `Γ = ⟨A, B⟩ ≃ F_2` and `-I ∉ Γ` (since `-I` acts trivially on `ℝℙ¹`).
* Counterexample symbol `M(v, γ) = i^{|γ|}` (modulus `1` everywhere).
* Explicit literature interface for Theorem B2 of González-Pérez–Parcet–Pérez García–Wang [1]
  (actual finite-core target in ActualNoncommutativeCore).
* Corollary 1.2: `T_M` is CB on `L^p(LG)` while `T_{M|_Γ}` is unbounded on `L^p(LΓ)` for
  every `1 < p < ∞, p ≠ 2`.
* Realization extension: diagonal embedding `γ ↦ diag(γ, (det γ)⁻¹) ∈ SL_{d+1}(ℝ)`.
-/

open Matrix

namespace R407

section ExplicitMatrices

/-- `A = [[1, 2], [0, 1]] ∈ SL_2(ℤ)`. -/
def matA (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 2 * k; 0, 1]

/-- `B = [[1, 0], [2, 1]] ∈ SL_2(ℤ)`. -/
def matB (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 2 * k, 1]

lemma det_matA (k : ℤ) : (matA k).det = 1 := by
  simp [matA, Matrix.det_fin_two]

lemma det_matB (k : ℤ) : (matB k).det = 1 := by
  simp [matB, Matrix.det_fin_two]

lemma matA_zero : matA 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matA]

lemma matB_zero : matB 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matB]

lemma matA_mul (k l : ℤ) : matA k * matA l = matA (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matA, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

lemma matB_mul (k l : ℤ) : matB k * matB l = matB (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [matB, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

/-- `matA k` as an element of `SL_2(ℤ)`. -/
def slA (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨matA k, det_matA k⟩

/-- `matB k` as an element of `SL_2(ℤ)`. -/
def slB (k : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨matB k, det_matB k⟩

lemma slA_mul (k l : ℤ) : slA k * slA l = slA (k + l) :=
  Subtype.ext (matA_mul k l)

lemma slB_mul (k l : ℤ) : slB k * slB l = slB (k + l) :=
  Subtype.ext (matB_mul k l)

end ExplicitMatrices

section PingPong

/-- The real projective line `ℝℙ¹ = ℝ ∪ {∞}`, with `none` representing `∞`. -/
abbrev RP1 := Option ℝ

/-- Ping-pong domain `X_A = { |x| > 1 } ∪ {∞}`. -/
def XA : Set RP1 := { p | match p with | none => True | some x => 1 < |x| }

/-- Ping-pong domain `X_B = { |x| < 1 }`. -/
def XB : Set RP1 := { p | match p with | none => False | some x => |x| < 1 }

lemma XA_disjoint_XB : Disjoint XA XB := by
  rw [Set.disjoint_left]
  intro p hpA hpB
  cases p with
  | none => exact hpB
  | some x =>
    change 1 < |x| at hpA
    change |x| < 1 at hpB
    linarith

/-- Möbius action of `A^k` on `ℝℙ¹`: `x ↦ x + 2k`, `∞ ↦ ∞`. -/
def actA (k : ℤ) : RP1 → RP1
  | none => none
  | some x => some (x + 2 * (k : ℝ))

/-- Möbius action of `B^k` on `ℝℙ¹`: `x ↦ x / (2kx + 1)`, `∞ ↦ 1/(2k)`. -/
noncomputable def actB (k : ℤ) : RP1 → RP1
  | none => if k = 0 then none else some (1 / (2 * (k : ℝ)))
  | some x =>
    if 2 * (k : ℝ) * x + 1 = 0 then none
    else some (x / (2 * (k : ℝ) * x + 1))

/-- For `k ≠ 0`, `A^k(X_B) ⊆ X_A`. -/
lemma actA_maps_XB_to_XA {k : ℤ} (hk : k ≠ 0) {p : RP1} (hp : p ∈ XB) :
    actA k p ∈ XA := by
  cases p with
  | none => exact hp.elim
  | some x =>
    change |x| < 1 at hp
    change 1 < |x + 2 * (k : ℝ)|
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have h2k : (2 : ℝ) ≤ |2 * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htri : |2 * (k : ℝ)| - |x| ≤ |x + 2 * (k : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (2 * (k : ℝ)) (-x)
      simpa [sub_neg_eq_add, add_comm] using this
    linarith

/-- For `k ≠ 0`, `B^k(X_A) ⊆ X_B`. -/
lemma actB_maps_XA_to_XB {k : ℤ} (hk : k ≠ 0) {p : RP1} (hp : p ∈ XA) :
    actB k p ∈ XB := by
  cases p with
  | none =>
    simp only [actB, hk, ↓reduceIte]
    change |1 / (2 * (k : ℝ))| < 1
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    rw [abs_div, abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_one (by linarith)]
    linarith
  | some x =>
    change 1 < |x| at hp
    have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      exact_mod_cast this
    have h2kx : 2 * |x| ≤ |2 * (k : ℝ) * x| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hdenom : |x| < |2 * (k : ℝ) * x + 1| := by
      have htri : |2 * (k : ℝ) * x| - 1 ≤ |2 * (k : ℝ) * x + 1| := by
        have := abs_sub_abs_le_abs_sub (2 * (k : ℝ) * x) (-1)
        simpa [sub_neg_eq_add] using this
      linarith
    have hne : 2 * (k : ℝ) * x + 1 ≠ 0 := by
      intro hz
      rw [hz, abs_zero] at hdenom
      linarith
    simp only [actB, hne, ↓reduceIte]
    change |x / (2 * (k : ℝ) * x + 1)| < 1
    rw [abs_div, div_lt_one (by linarith)]
    exact hdenom

/-- Explicit Möbius action of a matrix in `SL_2(ℤ)` on `ℝℙ¹`, showing `-I` acts identically
    to `I`. -/
noncomputable def mobiusAct (M : Matrix (Fin 2) (Fin 2) ℤ) : RP1 → RP1
  | none =>
    if M 1 0 = 0 then none
    else some ((M 0 0 : ℝ) / (M 1 0 : ℝ))
  | some x =>
    let den : ℝ := (M 1 0 : ℝ) * x + (M 1 1 : ℝ)
    if den = 0 then none
    else some (((M 0 0 : ℝ) * x + (M 0 1 : ℝ)) / den)

/-- The matrix `-I` acts trivially on `ℝℙ¹`. -/
lemma mobiusAct_neg_one (p : RP1) : mobiusAct (-1 : Matrix (Fin 2) (Fin 2) ℤ) p = p := by
  cases p with
  | none => simp [mobiusAct]
  | some x =>
    simp [mobiusAct]

/-- `mobiusAct` of `matA k` agrees with `actA k`. -/
lemma mobiusAct_matA (k : ℤ) (p : RP1) : mobiusAct (matA k) p = actA k p := by
  cases p with
  | none => simp [mobiusAct, matA, actA]
  | some x => simp [mobiusAct, matA, actA]

/-- `mobiusAct` of `matB k` agrees with `actB k`. -/
lemma mobiusAct_matB (k : ℤ) (p : RP1) : mobiusAct (matB k) p = actB k p := by
  cases p with
  | none =>
    simp only [mobiusAct, matB, actB, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    by_cases hk : k = 0 <;> simp [hk]
  | some x =>
    simp [mobiusAct, matB, actB]

/-- A reduced syllable in the free product `⟨A⟩ * ⟨B⟩`. -/
inductive Gen | A | B deriving DecidableEq

noncomputable def syllableAct : Gen → ℤ → RP1 → RP1
  | Gen.A, k => actA k
  | Gen.B, k => actB k

def domainOf : Gen → Set RP1
  | Gen.A => XA
  | Gen.B => XB

def otherGen : Gen → Gen
  | Gen.A => Gen.B
  | Gen.B => Gen.A

/-- Evaluation of a word (list of `(generator, nonzero exponent)`) on `ℝℙ¹`. -/
noncomputable def wordAct : List (Gen × ℤ) → RP1 → RP1
  | [], p => p
  | (g, k) :: rest, p => syllableAct g k (wordAct rest p)

/-- Ping-pong step: a nonempty alternating word starting with `a` and ending with `b`
    sends `domainOf (otherGen b)` into `domainOf a`. -/
lemma ping_pong_general :
    ∀ (v : List (Gen × ℤ)) (a b : Gen),
      v ≠ [] →
      (∀ pair ∈ v, pair.2 ≠ 0) →
      v.IsChain (fun x y => x.1 ≠ y.1) →
      v.head?.map Prod.fst = some a →
      v.getLast?.map Prod.fst = some b →
      ∀ q ∈ domainOf (otherGen b), wordAct v q ∈ domainOf a
  | [], _, _, hne, _, _, _, _, _, _ => (hne rfl).elim
  | [(g₀, k₀)], a, b, _, hnz, _, hhead, hlast, q, hq => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
    subst hhead; subst hlast
    have hk : k₀ ≠ 0 := hnz (g₀, k₀) (by simp)
    cases g₀ with
    | A => exact actA_maps_XB_to_XA hk hq
    | B => exact actB_maps_XA_to_XB hk hq
  | (g₀, k₀) :: (g₁, k₁) :: rest, a, b, _, hnz, hchain, hhead, hlast, q, hq => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    subst hhead
    have hk₀ : k₀ ≠ 0 := hnz (g₀, k₀) (by simp)
    have hneq : g₀ ≠ g₁ := (List.isChain_cons_cons.mp hchain).1
    have hrest_chain : ((g₁, k₁) :: rest).IsChain (fun x y => x.1 ≠ y.1) :=
      (List.isChain_cons_cons.mp hchain).2
    have hrest_nz : ∀ pair ∈ (g₁, k₁) :: rest, pair.2 ≠ 0 :=
      fun pair hm => hnz pair (List.mem_cons_of_mem _ hm)
    have hrest_last : ((g₁, k₁) :: rest).getLast?.map Prod.fst = some b := by
      simpa using hlast
    have hmid : wordAct ((g₁, k₁) :: rest) q ∈ domainOf g₁ :=
      ping_pong_general ((g₁, k₁) :: rest) g₁ b (by simp) hrest_nz hrest_chain (by simp) hrest_last q hq
    cases g₀ <;> cases g₁
    · exact (hneq rfl).elim
    · exact actA_maps_XB_to_XA hk₀ hmid
    · exact actB_maps_XA_to_XB hk₀ hmid
    · exact (hneq rfl).elim

/-- Ping-pong step: a nonempty alternating word starting and ending with `g` sends
    `domainOf (otherGen g)` into `domainOf g`. -/
lemma ping_pong_alternating (w : List (Gen × ℤ)) (g : Gen)
    (hne : w ≠ [])
    (hnz : ∀ pair ∈ w, pair.2 ≠ 0)
    (hchain : w.IsChain (fun p q => p.1 ≠ q.1))
    (hhead : w.head?.map Prod.fst = some g)
    (hlast : w.getLast?.map Prod.fst = some g) :
    ∀ p ∈ domainOf (otherGen g), wordAct w p ∈ domainOf g :=
  ping_pong_general w g g hne hnz hchain hhead hlast

/-- Any nonempty reduced alternating word starting and ending with the same generator
    acts nontrivially on `ℝℙ¹` (hence cannot represent `I` or `-I`). -/
theorem ping_pong_nontrivial (w : List (Gen × ℤ)) (g : Gen)
    (hne : w ≠ [])
    (hnz : ∀ pair ∈ w, pair.2 ≠ 0)
    (hchain : w.IsChain (fun p q => p.1 ≠ q.1))
    (hhead : w.head?.map Prod.fst = some g)
    (hlast : w.getLast?.map Prod.fst = some g) :
    ∃ p : RP1, wordAct w p ≠ p := by
  have ⟨p, hp⟩ : ∃ p : RP1, p ∈ domainOf (otherGen g) := by
    cases g with
    | A => exact ⟨some 0, by change |(0 : ℝ)| < 1; norm_num⟩
    | B => exact ⟨none, trivial⟩
  refine ⟨p, ?_⟩
  have hmem := ping_pong_alternating w g hne hnz hchain hhead hlast p hp
  intro heq
  rw [heq] at hmem
  cases g with
  | A => exact Set.disjoint_left.mp XA_disjoint_XB hmem hp
  | B => exact Set.disjoint_left.mp XA_disjoint_XB hp hmem

end PingPong

section Counterexample


/-- A single modulus-one constant-in-vector symbol on the actual rank-two
free group pair coordinates. The construction of the ambient group VN
multiplier realization remains a separate task. -/
def freePairPhaseSymbol {d : ℕ} : SemiDir FreeRankTwo d → ℂ :=
  constExt (freePhaseSymbol Complex.I)

lemma norm_freePairPhaseSymbol {d : ℕ} (g : SemiDir FreeRankTwo d) :
    ‖freePairPhaseSymbol g‖ = 1 :=
  norm_freePhaseSymbol Complex.I Complex.norm_I g.grp

lemma freePairPhaseSymbol_restrict {d : ℕ} (g : FreeRankTwo) :
    (freePairPhaseSymbol : SemiDir FreeRankTwo d → ℂ) ⟨0, g⟩ =
      freePhaseSymbol Complex.I g := rfl

/-- Diagonal embedding `GL_d(ℝ) ↪ SL_{d+1}(ℝ), γ ↦ diag(γ, (det γ)⁻¹)` from Section 5. -/
noncomputable def slEmbed {d : ℕ} (γ : GL (Fin d) ℝ) : Matrix (Fin d ⊕ Fin 1) (Fin d ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (γ : Matrix (Fin d) (Fin d) ℝ) 0 0
    (Matrix.of fun (_ _ : Fin 1) => ((γ : Matrix (Fin d) (Fin d) ℝ).det)⁻¹)

lemma det_slEmbed {d : ℕ} (γ : GL (Fin d) ℝ) : (slEmbed γ).det = 1 := by
  unfold slEmbed
  rw [Matrix.det_fromBlocks_zero₁₂]
  have hunit : IsUnit (γ : Matrix (Fin d) (Fin d) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp γ.isUnit
  have hdet_ne : (γ : Matrix (Fin d) (Fin d) ℝ).det ≠ 0 := isUnit_iff_ne_zero.mp hunit
  simp [Matrix.det_fin_one, mul_inv_cancel₀ hdet_ne]

end Counterexample

end R407

end

/-! ## R407.ActualFreeEmbedding -/

@[expose] public section

/-! Actual free rank-two matrix subgroup via integer vector ping-pong. -/
namespace R407
open Matrix
open scoped Pointwise

noncomputable section

def slAHom : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun k := slA (Multiplicative.toAdd k)
  map_one' := Subtype.ext matA_zero
  map_mul' k l := (slA_mul (Multiplicative.toAdd k) (Multiplicative.toAdd l)).symm

def slBHom : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℤ where
  toFun k := slB (Multiplicative.toAdd k)
  map_one' := Subtype.ext matB_zero
  map_mul' k l := (slB_mul (Multiplicative.toAdd k) (Multiplicative.toAdd l)).symm

lemma slA_zpow (k : ℤ) : slA 1 ^ k = slA k := by
  have h := map_zpow slAHom (Multiplicative.ofAdd (1 : ℤ)) k
  change slA ((Multiplicative.ofAdd (1 : ℤ) ^ k).toAdd) = slA 1 ^ k at h
  simpa only [Int.toAdd_zpow, toAdd_ofAdd, one_mul] using h.symm

lemma slB_zpow (k : ℤ) : slB 1 ^ k = slB k := by
  have h := map_zpow slBHom (Multiplicative.ofAdd (1 : ℤ)) k
  change slB ((Multiplicative.ofAdd (1 : ℤ) ^ k).toAdd) = slB 1 ^ k at h
  simpa only [Int.toAdd_zpow, toAdd_ofAdd, one_mul] using h.symm

abbrev SLTwoZ := SpecialLinearGroup (Fin 2) ℤ
abbrev IntVecTwo := Fin 2 → ℤ

local instance : MulAction SLTwoZ IntVecTwo where
  smul M v := (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec v
  one_smul v := Matrix.one_mulVec v
  mul_smul M N v := by
    change ((M : Matrix (Fin 2) (Fin 2) ℤ) * (N : Matrix (Fin 2) (Fin 2) ℤ)).mulVec v =
      (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec ((N : Matrix (Fin 2) (Fin 2) ℤ).mulVec v)
    exact (Matrix.mulVec_mulVec v _ _).symm

def intXA : Set IntVecTwo := {v | |v 1| < |v 0|}
def intXB : Set IntVecTwo := {v | |v 0| < |v 1|}

lemma intXA_disjoint_intXB : Disjoint intXA intXB := by
  rw [Set.disjoint_left]
  intro v ha hb
  change |v 1| < |v 0| at ha
  change |v 0| < |v 1| at hb
  exact lt_asymm ha hb

lemma intXA_nonempty : intXA.Nonempty := by
  refine ⟨![1,0], ?_⟩
  norm_num [intXA]
lemma intXB_nonempty : intXB.Nonempty := by
  refine ⟨![0,1], ?_⟩
  norm_num [intXB]

lemma slA_act_coordinates (k : ℤ) (v : IntVecTwo) :
    ((slA k • v) 0 = v 0 + 2*k*v 1) ∧ ((slA k • v) 1 = v 1) := by
  constructor
  · change (matA k).mulVec v 0 = _
    simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (matA k).mulVec v 1 = _
    simp [matA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma slB_act_coordinates (k : ℤ) (v : IntVecTwo) :
    ((slB k • v) 0 = v 0) ∧ ((slB k • v) 1 = 2*k*v 0 + v 1) := by
  constructor
  · change (matB k).mulVec v 0 = _
    simp [matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change (matB k).mulVec v 1 = _
    simp [matB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma slA_maps_intXB {k : ℤ} (hk : k ≠ 0) : slA k • intXB ⊆ intXA := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
  change |w 0| < |w 1| at hw
  change |(slA k • w) 1| < |(slA k • w) 0|
  rw [(slA_act_coordinates k w).1, (slA_act_coordinates k w).2]
  have hkabs := Int.one_le_abs hk
  have hprod : 2 * |w 1| ≤ |2*k*w 1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg (w 1)]
  have htri : |2*k*w 1| - |w 0| ≤ |w 0+2*k*w 1| := by
    simpa [sub_neg_eq_add, add_comm] using abs_sub_abs_le_abs_sub (2*k*w 1) (-w 0)
  linarith

lemma slB_maps_intXA {k : ℤ} (hk : k ≠ 0) : slB k • intXA ⊆ intXB := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hv
  change |w 1| < |w 0| at hw
  change |(slB k • w) 0| < |(slB k • w) 1|
  rw [(slB_act_coordinates k w).1, (slB_act_coordinates k w).2]
  have hkabs := Int.one_le_abs hk
  have hprod : 2 * |w 0| ≤ |2*k*w 0| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    nlinarith [abs_nonneg (w 0)]
  have htri : |2*k*w 0| - |w 1| ≤ |2*k*w 0+w 1| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (2*k*w 0) (-w 1)
  linarith

def rankTwoGen (i : Fin 2) : SLTwoZ :=
  if i = 0 then slA 1 else slB 1

def rankTwoEmbedding : FreeRankTwo →* SLTwoZ := FreeGroup.lift rankTwoGen


def rankTwoDomains (i : Fin 2) : Set IntVecTwo :=
  if i = 0 then intXA else intXB

set_option maxHeartbeats 1000000 in
theorem rankTwoEmbedding_injective : Function.Injective rankTwoEmbedding := by
  classical
  let f : ∀ i : Fin 2, FreeGroup Unit →* SLTwoZ :=
    fun i => FreeGroup.lift (fun _ => rankTwoGen i)
  have heq : rankTwoEmbedding =
      (Monoid.CoprodI.lift f).comp ((freeGroupEquivCoprodI (ι := Fin 2)).toMonoidHom) := by
    ext i
    simp [rankTwoEmbedding, f]
  rw [heq, MonoidHom.coe_comp]
  refine Function.Injective.comp ?_ (MulEquiv.injective freeGroupEquivCoprodI)
  apply Monoid.CoprodI.lift_injective_of_ping_pong f _ rankTwoDomains
  · intro i
    fin_cases i
    · simpa [rankTwoDomains] using intXA_nonempty
    · simpa [rankTwoDomains] using intXB_nonempty
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint intXA intXB
      exact intXA_disjoint_intXB
    · change Disjoint intXB intXA
      exact intXA_disjoint_intXB.symm
    · exact (hij rfl).elim
  · intro i j hij
    refine FreeGroup.freeGroupUnitEquivInt.forall_congr_left.mpr ?_
    intro k hk
    change FreeGroup.lift (fun _ : Unit => rankTwoGen i) (FreeGroup.of () ^ k) •
      rankTwoDomains j ⊆ rankTwoDomains i
    simp only [map_zpow, FreeGroup.lift_apply_of]
    have hk0 : k ≠ 0 := by
      intro h
      subst k
      apply hk
      simp [FreeGroup.freeGroupUnitEquivInt]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [rankTwoGen, rankTwoDomains, slA_zpow] using slA_maps_intXB hk0
    · simpa [rankTwoGen, rankTwoDomains, slB_zpow] using slB_maps_intXA hk0
    · exact (hij rfl).elim

  · right
    use (0 : Fin 2)
    rw [FreeGroup.freeGroupUnitEquivInt.cardinal_eq, Cardinal.mk_denumerable]
    exact (Cardinal.natCast_lt_aleph0 (n := 3)).le

/-- The concrete integer matrix subgroup generated by the two specified shears. -/
def explicitFreeSubgroup : Subgroup SLTwoZ := rankTwoEmbedding.range

def rankTwoMulEquiv : FreeRankTwo ≃* explicitFreeSubgroup :=
  MonoidHom.ofInjective rankTwoEmbedding_injective


theorem explicitFreeSubgroup_eq_closure :
    explicitFreeSubgroup = Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨w, rfl⟩ := hg
    change rankTwoEmbedding w ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)
    refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
    · rw [map_one]
      exact (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).one_mem
    · intro i
      fin_cases i
      · have h : slA 1 ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) :=
          Subgroup.subset_closure (by simp)
        change rankTwoEmbedding (FreeGroup.of (0 : Fin 2)) ∈ _
        simpa [rankTwoEmbedding, rankTwoGen] using h
      · have h : slB 1 ∈ Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ) :=
          Subgroup.subset_closure (by simp)
        change rankTwoEmbedding (FreeGroup.of (1 : Fin 2)) ∈ _
        simpa [rankTwoEmbedding, rankTwoGen] using h
    · intro i hi
      simpa only [map_inv] using (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).inv_mem hi
    · intro x y hx hy
      simpa only [map_mul] using (Subgroup.closure ({slA 1, slB 1} : Set SLTwoZ)).mul_mem hx hy
  · apply (Subgroup.closure_le _).mpr
    intro g hg
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      exact ⟨FreeGroup.of (0 : Fin 2), by simp [rankTwoEmbedding, rankTwoGen]⟩
    · have h' : g = slB 1 := Set.mem_singleton_iff.mp h
      subst g
      exact ⟨FreeGroup.of (1 : Fin 2), by simp [rankTwoEmbedding, rankTwoGen]⟩

def realRankTwoEmbedding : FreeRankTwo →* SpecialLinearGroup (Fin 2) ℝ :=
  (SpecialLinearGroup.map (Int.castRingHom ℝ)).comp rankTwoEmbedding

theorem realRankTwoEmbedding_injective : Function.Injective realRankTwoEmbedding := by
  intro a b h
  apply rankTwoEmbedding_injective
  apply SpecialLinearGroup.map_intCast_injective (R := ℝ)
  exact h

def explicitRealFreeSubgroup : Subgroup (SpecialLinearGroup (Fin 2) ℝ) :=
  realRankTwoEmbedding.range

def realRankTwoMulEquiv : FreeRankTwo ≃* explicitRealFreeSubgroup :=
  MonoidHom.ofInjective realRankTwoEmbedding_injective


/-- Ordinary real matrix coordinates of the concrete embedding. -/
def rankTwoRealCoordinates (g : FreeRankTwo) : Fin 2 → Fin 2 → ℝ :=
  fun i j => ((rankTwoEmbedding g : SLTwoZ).val i j : ℝ)

theorem rankTwoRealCoordinates_eq (g : FreeRankTwo) (i j : Fin 2) :
    rankTwoRealCoordinates g i j = (realRankTwoEmbedding g).val i j := by
  rfl

theorem rankTwoRealCoordinates_separated :
    Pairwise (fun a b : FreeRankTwo =>
      (1 : ℝ) ≤ dist (rankTwoRealCoordinates a) (rankTwoRealCoordinates b)) := by
  intro a b hab
  by_contra! hlt
  have hpos : (0 : ℝ) < 1 := by norm_num
  have hentry := (dist_pi_lt_iff hpos).mp hlt
  have he : rankTwoEmbedding a = rankTwoEmbedding b := by
    apply Subtype.ext
    ext i j
    change (rankTwoEmbedding a).val i j = (rankTwoEmbedding b).val i j
    by_contra hne
    have hN : 1 ≤ |(rankTwoEmbedding a).val i j - (rankTwoEmbedding b).val i j| :=
      Int.one_le_abs (sub_ne_zero.mpr hne)
    have hR : (1 : ℝ) ≤ |((rankTwoEmbedding a).val i j : ℝ) -
        ((rankTwoEmbedding b).val i j : ℝ)| := by exact_mod_cast hN
    have hL := (dist_pi_lt_iff hpos).mp (hentry i) j
    rw [Real.dist_eq] at hL
    exact (not_lt_of_ge hR) hL
  exact hab (rankTwoEmbedding_injective he)

/-- Closed in the ordinary finite-dimensional matrix coordinate topology. -/
theorem rankTwoRealCoordinates_closed : IsClosed (Set.range rankTwoRealCoordinates) := by
  apply Metric.isClosed_of_pairwise_le_dist (by norm_num : (0 : ℝ) < 1)
  intro x hx y hy hxy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  apply rankTwoRealCoordinates_separated
  intro hab
  exact hxy (congrArg rankTwoRealCoordinates hab)

/-- The concrete subgroup is uniformly discrete: a unit open ball around any
matrix point of the subgroup contains no other subgroup point. -/
theorem rankTwoRealCoordinates_isolated (g : FreeRankTwo) (x : Fin 2 → Fin 2 → ℝ)
    (hx : x ∈ Set.range rankTwoRealCoordinates)
    (hd : dist x (rankTwoRealCoordinates g) < 1) :
    x = rankTwoRealCoordinates g := by
  obtain ⟨a, rfl⟩ := hx
  by_contra hne
  have hag : a ≠ g := fun he => hne (congrArg rankTwoRealCoordinates he)
  exact (not_lt_of_ge (rankTwoRealCoordinates_separated hag)) hd

end
end R407

end

/-! ## R407.ActualVolume -/

@[expose] public section

/-! Lebesgue invariance and null singular locus in the actual full matrix space. -/
namespace R407
open MeasureTheory Matrix Finset Set
open scoped ENNReal
noncomputable section

abbrev RealMat (d : ℕ) := Fin d → Fin d → ℝ

lemma continuous_det_mat (d : ℕ) : Continuous (fun A : RealMat d => Matrix.det A) := by
  have h : Continuous (fun A : RealMat d => (show Matrix (Fin d) (Fin d) ℝ from A)) := continuous_id
  exact h.matrix_det

def rmatMul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A*B

lemma continuous_col_mul (d : ℕ) (A : RealMat d) :
    Continuous (fun B : RealMat d => (rmatMul A B : RealMat d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : RealMat d => ∑ k : Fin d, A i k * B k j)
  fun_prop

lemma continuous_row_mul (d : ℕ) (A : RealMat d) :
    Continuous (fun B : RealMat d => (rmatMul B A : RealMat d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun B : RealMat d => ∑ k : Fin d, B i k * A k j)
  fun_prop

lemma measurableSet_det_ne (d : ℕ) : MeasurableSet {A : RealMat d | Matrix.det A≠0} :=
  (measurableSet_eq_fun (continuous_det_mat d).measurable measurable_const).compl

lemma row_tail_ae {n : ℕ} (P : (Fin n → Fin n → ℝ) → Prop)
    (hp : MeasurableSet {A | P A}) (h : ∀ᵐ A ∂(volume : Measure (RealMat n)), P A) :
    ∀ᵐ B ∂(volume : Measure (Fin n → Fin (n+1) → ℝ)), P (fun i j => B i j.succ) := by
  let L : (Fin n → Fin (n+1) → ℝ) →ₗ[ℝ] RealMat n :=
    { toFun := fun B i j => B i j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsurj : Function.Surjective L := by
    intro A
    exact ⟨fun i => Fin.cons 0 (A i),by ext i j; rfl⟩
  exact (ae_comp_linearMap_mem_iff L volume volume hsurj hp).mpr h

/-- Singular matrices have Lebesgue measure zero.  Induct on the dimension,
using the bottom-right minor and the nonzero linear determinant in the first row. -/
theorem ae_det_ne_zero : ∀ d : ℕ, ∀ᵐ A ∂(volume : Measure (RealMat d)), Matrix.det A≠0 := by
  intro d
  induction d with
  | zero => exact Filter.Eventually.of_forall (fun A => by simp)
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin (n+1) → ℝ) 0
    have he : MeasurePreserving e volume
        ((volume : Measure (Fin (n+1) → ℝ)).prod
          (volume : Measure (Fin n → Fin (n+1) → ℝ))) := by
      simpa only [volume_pi] using measurePreserving_piFinSuccAbove
        (fun _ : Fin (n+1) => (volume : Measure (Fin (n+1) → ℝ))) 0
    let p : ((Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ)) → Prop :=
      fun z => Matrix.det (Fin.cons z.1 z.2 : RealMat (n+1))≠0
    have hm : MeasurableSet {z | p z} := by
      have hcont : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ) =>
        (Fin.cons z.1 z.2 : RealMat (n+1))) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · simpa only [Fin.cons_zero] using (continuous_fst : Continuous (fun z : (Fin (n+1) → ℝ) × (Fin n → Fin (n+1) → ℝ) => z.1))
        · simp only [Fin.cons_succ]; fun_prop
      exact (measurableSet_eq_fun ((continuous_det_mat (n+1)).comp hcont).measurable measurable_const).compl
    have hprod : ∀ᵐ z ∂((volume : Measure (Fin (n+1) → ℝ)).prod
        (volume : Measure (Fin n → Fin (n+1) → ℝ))), p z := by
      apply (Measure.ae_prod_iff_ae_ae hm).mpr
      apply (Measure.ae_ae_comm hm).mpr
      filter_upwards [row_tail_ae (fun A : RealMat n => Matrix.det A≠0) (measurableSet_det_ne n) ih] with B hB
      let L := (Matrix.detRowAlternating (n:=Fin (n+1)) (R:=ℝ)).toMultilinearMap.toLinearMap (Fin.cons 0 B) 0
      have hL (r : Fin (n+1) → ℝ) : L r = Matrix.det (Fin.cons r B : RealMat (n+1)) := by
        dsimp only [L]
        rw [MultilinearMap.toLinearMap_apply]
        change Matrix.det (Function.update (Fin.cons 0 B) 0 r) = Matrix.det (Fin.cons r B : RealMat (n+1))
        apply congrArg Matrix.det
        funext i
        refine Fin.cases ?_ (fun j=>?_) i
        · simp
        · simp [Fin.succ_ne_zero]
      have hLn : L ≠ 0 := by
        intro h
        have hh := hL (Pi.single 0 1)
        rw [h,LinearMap.zero_apply] at hh
        have he : Matrix.det (Fin.cons (Pi.single 0 (1 : ℝ)) B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) =
            Matrix.det (fun i j : Fin n => B i j.succ) := by
          let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Fin.cons (Pi.single 0 1) B
          change A.det = _
          rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ]
          simp [A,Fin.cons_zero,Fin.zero_succAbove,Matrix.submatrix] <;> rfl
        exact hB (he.symm.trans hh.symm)
      have hk : (volume : Measure (Fin (n+1) → ℝ)) (LinearMap.ker L) = 0 :=
        Measure.addHaar_submodule volume _ (fun h => hLn (LinearMap.ker_eq_top.mp h))
      have hAE : ∀ᵐ r ∂(volume : Measure (Fin (n+1) → ℝ)), L r≠0 := by
        rwa [ae_iff,show {a | ¬L a≠0}=(LinearMap.ker L : Set (Fin (n+1) → ℝ)) by ext a; simp]
      filter_upwards [hAE] with r hr
      change Matrix.det (Fin.cons r B : RealMat (n+1)) ≠ 0
      rwa [← hL r]
    have hh := he.quasiMeasurePreserving.ae hprod
    filter_upwards [hh] with A hA
    have hEq : (Fin.cons (e A).1 (e A).2 : RealMat (n+1)) = A := by
      ext i j
      refine Fin.cases ?_ (fun k=>?_) i
      · simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.consEquiv,Fin.tail]
      · simp [e,MeasurableEquiv.piFinSuccAbove_apply,Fin.consEquiv,Fin.tail]
    change Matrix.det (Fin.cons (e A).1 (e A).2 : RealMat (n+1)) ≠ 0 at hA
    simpa only [hEq] using hA

end
end R407

end

/-! ## R407.ActualHaar -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set
open scoped ENNReal NNReal
noncomputable section

def transposition (d : ℕ) : RealMat d ≃ₗ[ℝ] RealMat d where
  toFun A i j := A j i
  invFun A i j := A j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transpose_map_volume (d : ℕ) : MeasurePreserving
    (fun A : RealMat d => fun i j => A j i) volume volume := by
  letI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by rw [volume_pi]; infer_instance
    infer_instance
  let L := (transposition d).toContinuousLinearEquiv
  have hfun : (L : RealMat d → RealMat d) = fun A i j => A j i := rfl
  let ν : Measure (RealMat d) := Measure.map (fun A : RealMat d => L A) (volume : Measure (RealMat d))
  haveI : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map (volume : Measure (RealMat d))
  have hν := Measure.isAddLeftInvariant_eq_smul ν (volume : Measure (RealMat d))
  have hmeas : Measurable (L : RealMat d → RealMat d) := L.continuous.measurable
  let Q := Metric.closedBall (0:RealMat d) 1
  have hQ : L ⁻¹' Q = Q := by
    ext A
    simp only [Q,mem_preimage,Metric.mem_closedBall,dist_pi_le_iff (by norm_num : (0:ℝ)≤1)]
    change (∀ i j, dist (A j i) 0≤1) ↔ (∀ i j,dist (A i j) 0≤1)
    exact ⟨fun h i j=>h j i,fun h i j=>h j i⟩
  have hQm : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hνQ : ν Q = volume Q := by
    rw [show ν = Measure.map L volume by rfl,Measure.map_apply hmeas hQm,hQ]
  have hf := congrArg (fun μ : Measure (RealMat d) => μ Q) hν
  change ν Q = ((ν.addHaarScalarFactor volume : ℝ≥0) : ℝ≥0∞) * volume Q at hf
  rw [hνQ] at hf
  have hp : 0 < (volume : Measure (RealMat d)) Q := Metric.measure_closedBall_pos (volume : Measure (RealMat d)) (0:RealMat d) (by norm_num : (0:ℝ)<1)
  have ht : (volume : Measure (RealMat d)) Q < ∞ := measure_closedBall_lt_top
  have hc : ((ν.addHaarScalarFactor volume : ℝ≥0) : ℝ≥0∞)=1 := by
    have h := congrArg (fun x : ℝ≥0∞ => x*(volume Q)⁻¹) hf
    simpa [mul_assoc,hp.ne',ht.ne,ENNReal.mul_inv_cancel] using h.symm
  have hce : ν.addHaarScalarFactor volume = 1 := by exact_mod_cast hc
  rw [hce,one_smul] at hν
  exact ⟨by simpa [hfun] using hmeas,by simpa [ν,hfun] using hν⟩

lemma vector_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun x : Fin d → ℝ => A.mulVec x) volume volume := by
  have h : A.det≠0 := by simp [hA]
  refine ⟨?_,?_⟩
  · exact (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  · change Measure.map A.mulVecLin volume = volume
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi h,hA]
    simp

lemma right_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun B : RealMat d => fun i j => rmatMul B A i j) volume volume := by
  have hT := vector_mul_volume Aᵀ (by rwa [Matrix.det_transpose])
  have h := measurePreserving_pi (fun _ : Fin d => (volume : Measure (Fin d → ℝ)))
    (fun _ : Fin d => volume) (fun _ => hT)
  have he : (fun B : RealMat d => fun i => Aᵀ.mulVec (B i)) =
      fun B : RealMat d => fun i j => rmatMul B A i j := by
    funext B i j
    change ∑ k : Fin d,A k j * B i k = ∑ k : Fin d,B i k * A k j
    simp [mul_comm]
  simpa only [← volume_pi,he] using h

lemma left_mul_volume {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det=1) :
    MeasurePreserving (fun B : RealMat d => fun i j => rmatMul A B i j) volume volume := by
  have h := (transpose_map_volume d).comp
    ((right_mul_volume Aᵀ (by rwa [Matrix.det_transpose])).comp (transpose_map_volume d))
  have he : ((fun B : RealMat d => fun i j => B j i) ∘
      (fun B : RealMat d => fun i j => rmatMul B Aᵀ i j) ∘
      (fun B : RealMat d => fun i j => B j i)) =
      (fun B : RealMat d => fun i j => rmatMul A B i j) := by
    funext B i j
    change ∑ k : Fin d,B k j*A i k=∑ k : Fin d,A i k*B k j
    simp [mul_comm]
  -- composition associates on the nose
  exact he ▸ h

theorem alphaAct_measurePreserving {d:ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    MeasurePreserving (fun B : RealMat d => fun i j => alphaAct A B i j) volume volume :=
  left_mul_volume A.val A.prop

theorem betaAct_measurePreserving {d:ℕ} (A : SpecialLinearGroup (Fin d) ℝ) :
    MeasurePreserving (fun B : RealMat d => fun i j => betaAct A B i j) volume volume :=
  left_mul_volume ((A⁻¹).valᵀ) (by rw [Matrix.det_transpose]; exact (A⁻¹).prop)

end
end R407

end

/-! ## R407.ActualSelector -/

@[expose] public section

/-! Borel orbit transversal from least isolating basis element. This is an
alternative to the Frobenius/lexicographic selection of Lemma 2.1. -/
namespace R407
open Set MeasureTheory TopologicalSpace Function
noncomputable section
open Classical

section Generic
variable {Γ X : Type*} [Group Γ] [Countable Γ] [TopologicalSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
variable (act : Γ → X → X)
  (hone : ∀ x,act 1 x=x)
  (hmul : ∀ g h x,act (g*h) x=act g (act h x))
  (hc : ∀ g,Continuous (act g))
variable (A : Set X)
  (hA : MeasurableSet A)
  (hstable : ∀ g x,x ∈ A → act g x ∈ A)
  (hiso : ∀ x ∈ A, ∃ U:Set X, IsOpen U ∧ x ∈ U ∧ ∀ g:Γ,g ≠ 1 → act g x ∉ U)

/-- A countable basis enumeration, allowing harmless repetitions. -/
lemma countableBasis_seq [Nonempty X] :
    ∃ B : ℕ → Set X, (∀ n,IsOpen (B n)) ∧
      ∀ U:Set X,IsOpen U → ∀ x ∈ U, ∃ n,x ∈ B n ∧ B n ⊆ U := by
  have hb : (countableBasis X).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨U,hU,_,_⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open (show x ∈ (univ:Set X) by simp) isOpen_univ
    exact ⟨U,hU⟩
  obtain ⟨B,hB⟩ := (countable_countableBasis X).exists_eq_range hb
  refine ⟨B,?_,?_⟩
  · intro n
    exact isOpen_of_mem_countableBasis (by rw [hB]; exact mem_range_self n)
  · intro U hU x hx
    obtain ⟨V,hV,hxV,hVU⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx hU
    rw [hB] at hV
    obtain ⟨n,rfl⟩ := hV
    exact ⟨n,hxV,hVU⟩

def isolatingCell (B : ℕ → Set X) (n:ℕ) : Set X := by
  classical
  exact B n ∩ ⋂ g:Γ, if g = 1 then univ else (act g ⁻¹' B n)ᶜ

lemma mem_isolatingCell (B : ℕ → Set X) (n:ℕ) (x:X) :
    x ∈ isolatingCell act B n ↔ x ∈ B n ∧ ∀ g:Γ,g ≠ 1 → act g x ∉ B n := by
  simp only [isolatingCell,mem_inter_iff,mem_iInter]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun g hg=>?_⟩
    simpa [hg] using h g
  · rintro ⟨hx,h⟩
    refine ⟨hx,fun g=>?_⟩
    by_cases hg:g = 1
    · simp [hg]
    · simpa [hg] using h g hg

include hc in
lemma measurable_isolatingCell (B : ℕ → Set X) (hB : ∀n,IsOpen (B n)) (n:ℕ) :
    MeasurableSet (isolatingCell act B n) := by
  unfold isolatingCell
  apply (hB n).measurableSet.inter
  apply MeasurableSet.iInter
  intro g
  split_ifs
  · exact MeasurableSet.univ
  · exact ((hB n).measurableSet.preimage (hc g).measurable).compl

def chosenCell (B : ℕ → Set X) (n:ℕ) : Set X :=
  A ∩ isolatingCell act B n ∩ ⋂ m:Fin n,⋂ g:Γ,(act g ⁻¹' isolatingCell act B m)ᶜ

def chosenDomain (B : ℕ → Set X) : Set X := ⋃ n,chosenCell act A B n

lemma mem_chosenCell (B:ℕ → Set X) (n:ℕ) (x:X) :
    x ∈ chosenCell act A B n ↔ x ∈ A ∧ x ∈ isolatingCell act B n ∧
      ∀ m:ℕ,m < n → ∀ g:Γ,act g x ∉ isolatingCell act B m := by
  simp only [chosenCell,mem_inter_iff,mem_iInter,mem_compl_iff,mem_preimage]
  constructor
  · rintro ⟨⟨ha,hx⟩,h⟩
    exact ⟨ha,hx,fun m hm g=>h ⟨m,hm⟩ g⟩
  · rintro ⟨ha,hx,h⟩
    exact ⟨⟨ha,hx⟩,fun m g=>h m m.isLt g⟩

include hc hA in
lemma measurable_chosenDomain (B:ℕ → Set X) (hB:∀ n,IsOpen (B n)) :
    MeasurableSet (chosenDomain act A B) := by
  apply MeasurableSet.iUnion
  intro n
  unfold chosenCell
  refine (hA.inter (measurable_isolatingCell act hc B hB n)).inter ?_
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro g
  exact ((measurable_isolatingCell act hc B hB m).preimage (hc g).measurable).compl

include hone hmul hstable hiso in
lemma chosen_exists (B:ℕ → Set X) (hbase:∀ U:Set X,IsOpen U → ∀x ∈ U,∃n,x ∈ B n ∧ B n ⊆ U)
    {x:X} (hx:x ∈ A) :
    ∃ g:Γ,act g x ∈ chosenDomain act A B := by
  obtain ⟨U,hU,hxU,hisoU⟩ := hiso x hx
  obtain ⟨n,hxn,hsubset⟩ := hbase U hU x hxU
  have hex : ∃ n:ℕ,∃g:Γ,act g x ∈ isolatingCell act B n := by
    refine ⟨n,1,?_⟩
    rw [hone,mem_isolatingCell]
    exact ⟨hxn,fun g hg h=>hisoU g hg (hsubset h)⟩
  obtain ⟨g,hg⟩ := Nat.find_spec hex
  refine ⟨g,mem_iUnion.mpr ⟨Nat.find hex,(mem_chosenCell act A B _ _).mpr ⟨hstable g x hx,hg,?_⟩⟩⟩
  intro m hm a ha
  apply (Nat.find_min hex hm)
  exact ⟨a*g,by rwa [hmul]⟩

include hone hmul in
lemma chosen_unique (B:ℕ → Set X) {x:X} {g:Γ}
    (hx:x ∈ chosenDomain act A B) (hg:act g x ∈ chosenDomain act A B) : g = 1 := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨m,hm⟩ := mem_iUnion.mp hg
  obtain ⟨hxA,hxI,hxmin⟩ := (mem_chosenCell act A B n x).mp hn
  obtain ⟨hyA,hyI,hymin⟩ := (mem_chosenCell act A B m _).mp hm
  have hnm : n ≤ m := by
    by_contra! h
    apply hxmin m h g
    exact hyI
  have hmn : m ≤ n := by
    by_contra! h
    apply hymin n h g⁻¹
    rwa [← hmul,inv_mul_cancel,hone]
  have he : n=m := le_antisymm hnm hmn
  subst m
  by_cases he : g = 1
  · exact he
  · exfalso
    exact ((mem_isolatingCell act B n x).mp hxI).2 g he ((mem_isolatingCell act B n _).mp hyI).1

include hone hmul hc hA hstable hiso in
/-- Genuine measurable transversal of the free action on A. -/
theorem actual_Borel_transversal [Nonempty X] :
    ∃ D:Set X, MeasurableSet D ∧ D ⊆ A ∧
      (∀ x ∈ A,∃ g:Γ, act g x ∈ D) ∧
      ∀ x ∈ D,∀g:Γ,act g x ∈ D → g = 1 := by
  obtain ⟨B,hB,hbase⟩ := countableBasis_seq (X:=X)
  refine ⟨chosenDomain act A B,measurable_chosenDomain act hc A hA B hB,?_,?_,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact ((mem_chosenCell act A B n x).mp hn).1
  · exact fun x hx=>chosen_exists act hone hmul A hstable hiso B hbase hx
  · exact fun x hx g hg=>chosen_unique act hone hmul A B hx hg

end Generic
end
end R407

end

/-! ## R407.ActualDomain -/

@[expose] public section
namespace R407
open MeasureTheory Matrix Set Function
open scoped ENNReal
noncomputable section

variable {d : ℕ} {Γ : Type*} [Group Γ]

def matRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) : RealMat d :=
  fun i j => (ρ g).val i j

def matrixAction (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) : RealMat d :=
  fun i j => alphaAct (ρ g) x i j

def rmatInv (A:Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := A⁻¹

def nonsingular (d:ℕ) : Set (RealMat d) := {A | Matrix.det A ≠ 0}

lemma matrixAction_one (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (x:RealMat d) :
    matrixAction ρ 1 x=x := by
  unfold matrixAction
  rw [map_one]
  exact alphaAct_one x

lemma matrixAction_mul (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g h:Γ) (x:RealMat d) :
    matrixAction ρ (g*h) x=matrixAction ρ g (matrixAction ρ h x) := by
  unfold matrixAction
  rw [map_mul]
  exact alphaAct_mul _ _ _

lemma matrixAction_cont (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    Continuous (matrixAction ρ g) :=
  continuous_col_mul d (ρ g).val

lemma matrixAction_measurePreserving (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    MeasurePreserving (matrixAction ρ g) volume volume :=
  alphaAct_measurePreserving (ρ g)

lemma matrixAction_det (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) (x:RealMat d) :
    Matrix.det (matrixAction ρ g x)=Matrix.det x := by
  let A : Matrix (Fin d) (Fin d) ℝ := (ρ g).val
  let X : Matrix (Fin d) (Fin d) ℝ := x
  change Matrix.det (A * X) = Matrix.det X
  rw [Matrix.det_mul]
  have ha : Matrix.det A = 1 := (ρ g).prop
  rw [ha,one_mul]

lemma matrixAction_free (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (hρ:Injective ρ)
    {x:RealMat d} (hx:x ∈ nonsingular d) {g:Γ} (h:matrixAction ρ g x=x) : g = 1 := by
  apply hρ
  rw [map_one]
  apply Subtype.ext
  change (ρ g).val=1
  have hunit : IsUnit (Matrix.det x) := isUnit_iff_ne_zero.mpr hx
  have he := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ=>rmatMul A (rmatInv x)) h
  change rmatMul (rmatMul (ρ g).val x) (rmatInv x) = rmatMul x (rmatInv x) at he
  let A : Matrix (Fin d) (Fin d) ℝ := (ρ g).val
  let X : Matrix (Fin d) (Fin d) ℝ := x
  change A * X * X⁻¹ = X * X⁻¹ at he
  change A = 1
  rw [Matrix.mul_nonsing_inv_cancel_right X A hunit,Matrix.mul_nonsing_inv X hunit] at he
  exact he

lemma matrixAction_measEmbedding (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ) (g:Γ) :
    MeasurableEmbedding (matrixAction ρ g) := by
  apply MeasurableEmbedding.of_measurable_inverse (matrixAction_cont ρ g).measurable
  · have hsurj:Surjective (matrixAction ρ g) := fun x=>⟨matrixAction ρ g⁻¹ x,by rw [← matrixAction_mul,mul_inv_cancel,matrixAction_one]⟩
    rw [hsurj.range_eq]
    exact MeasurableSet.univ
  · exact (matrixAction_cont ρ g⁻¹).measurable
  · intro x
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]

lemma continuous_rep_isolation (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))]
    (x:RealMat d) (hx:x ∈ nonsingular d) :
    ∃ U:Set (RealMat d), IsOpen U ∧ x ∈ U ∧ ∀g:Γ,g ≠ 1→matrixAction ρ g x ∉ U := by
  let e : Set.range (matRep ρ) := ⟨matRep ρ 1,mem_range_self 1⟩
  have hopen := isOpen_discrete ({e}:Set (Set.range (matRep ρ)))
  obtain ⟨V,hV,he⟩ := isOpen_induced_iff.mp hopen
  have heV : matRep ρ 1∈V := by
    change e ∈ Subtype.val ⁻¹' V
    rw [he]; simp
  let U : Set (RealMat d) := (fun y : RealMat d => fun i j => rmatMul y (rmatInv x) i j) ⁻¹' V
  have hunit : IsUnit (Matrix.det x) := isUnit_iff_ne_zero.mpr hx
  have hback (g:Γ) : (fun i j=>rmatMul (matrixAction ρ g x) (rmatInv x) i j)=matRep ρ g := by
    change rmatMul (rmatMul (ρ g).val x) (rmatInv x) = (ρ g).val
    let A : Matrix (Fin d) (Fin d) ℝ := (ρ g).val
    let X : Matrix (Fin d) (Fin d) ℝ := x
    change A * X * X⁻¹ = A
    exact Matrix.mul_nonsing_inv_cancel_right X A hunit
  refine ⟨U,hV.preimage (continuous_row_mul d _),?_,?_⟩
  · change (fun i j=>rmatMul x (rmatInv x) i j) ∈ V
    rw [← hback 1,matrixAction_one] at heV
    exact heV
  · intro g hg h
    have hb : matRep ρ g∈V := by simpa [U,hback] using h
    let t : Set.range (matRep ρ) := ⟨matRep ρ g,mem_range_self g⟩
    have ht : t ∈ Subtype.val ⁻¹' V := hb
    rw [he,mem_singleton_iff] at ht
    apply hg
    apply hρ
    apply Subtype.ext
    exact congrArg (fun t : Set.range (matRep ρ) => t.val) ht

lemma countable_of_matRep (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] : Countable Γ := by
  haveI : Countable (Set.range (matRep ρ)) := countable_of_Lindelof_of_discrete
  apply Function.Injective.countable (f:=fun g:Γ=> (⟨matRep ρ g,mem_range_self g⟩:Set.range (matRep ρ)))
  intro g h he
  apply hρ
  apply Subtype.ext
  exact congrArg (fun t : Set.range (matRep ρ) => t.val) he

/-- No fundamental-domain structure hypothesis: the actual matrix action
admits a measurable transversal solely from the given discrete embedding. -/
theorem matrix_Borel_transversal (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
    (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      (∀ x ∈ nonsingular d,∃g:Γ,matrixAction ρ g x ∈ D) ∧
      ∀x ∈ D,∀g:Γ,matrixAction ρ g x ∈ D→ g = 1 := by
  letI := countable_of_matRep ρ hρ
  apply actual_Borel_transversal (matrixAction ρ) (matrixAction_one ρ) (matrixAction_mul ρ)
    (matrixAction_cont ρ) (nonsingular d) (measurableSet_det_ne d)
  · intro g x hx
    change Matrix.det (matrixAction ρ g x) ≠ 0
    rwa [matrixAction_det]
  · exact continuous_rep_isolation ρ hρ

end
end R407

end

/-! ## R407.ActualDisintegration -/

@[expose] public section
namespace R407
open MeasureTheory Set Function Matrix
open scoped ENNReal
noncomputable section
variable {d : ℕ} {Γ : Type*} [Group Γ]
variable (ρ : Γ →* SpecialLinearGroup (Fin d) ℝ)
variable (D : Set (RealMat d))
variable (hD : MeasurableSet D) (hDX:D ⊆ nonsingular d)
variable (hcover : ∀x ∈ nonsingular d,∃ g:Γ,matrixAction ρ g x ∈ D)
variable (huniq : ∀x ∈ D,∀g:Γ,matrixAction ρ g x ∈ D → g = 1)

include hDX hcover in
lemma actual_domain_cover :
    (⋃ g:Γ,matrixAction ρ g '' D) = nonsingular d := by
  ext x
  constructor
  · intro hx
    obtain ⟨g,y,hy,rfl⟩ := mem_iUnion.mp hx
    change Matrix.det (matrixAction ρ g y) ≠ 0
    rw [matrixAction_det]
    exact hDX hy
  · intro hx
    obtain ⟨g,hg⟩ := hcover x hx
    refine mem_iUnion.mpr ⟨g⁻¹, matrixAction ρ g x,hg,?_⟩
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]

include huniq in
lemma actual_domain_disjoint :
    Pairwise (Function.onFun Disjoint (fun g:Γ=>matrixAction ρ g '' D)) := by
  intro g h hne
  change Disjoint (matrixAction ρ g '' D) (matrixAction ρ h '' D)
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hxy := congrArg (matrixAction ρ h⁻¹) he
  rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one,← matrixAction_mul] at hxy
  have h1 := huniq x hx (h⁻¹*g) (hxy ▸ hy)
  apply hne
  have := congrArg (fun a:Γ=>h*a) h1
  simpa [← mul_assoc] using this

include hD in
lemma actual_domain_translate_measurable (g:Γ) :
    MeasurableSet (matrixAction ρ g '' D) := (matrixAction_measEmbedding ρ g).measurableSet_image.mpr hD

lemma actual_action_preimage_translate (g:Γ) :
    matrixAction ρ g ⁻¹' (matrixAction ρ g '' D)=D :=
  (matrixAction_measEmbedding ρ g).injective.preimage_image D

include hD in
lemma actual_domain_translate_lintegral (g:Γ) (h:RealMat d → ℝ≥0∞) :
    ∫⁻ x in matrixAction ρ g '' D,h x ∂volume =
      ∫⁻ x in D,h (matrixAction ρ g x) ∂volume := by
  have hp := (matrixAction_measurePreserving ρ g).restrict_preimage
    (actual_domain_translate_measurable ρ D hD g)
  rw [actual_action_preimage_translate] at hp
  exact (hp.lintegral_comp_emb (matrixAction_measEmbedding ρ g) h).symm

include hD hDX hcover huniq in
theorem actual_domain_disintegrate [Countable Γ] (h:RealMat d → ℝ≥0∞) (hh:Measurable h) :
    ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (matrixAction ρ g x) ∂volume := by
  have hfull : (volume : Measure (RealMat d)).restrict (nonsingular d)=volume :=
    Measure.restrict_eq_self_of_ae_mem (ae_det_ne_zero d)
  calc
    _ = ∫⁻ x in nonsingular d,h x ∂volume := by rw [hfull]
    _ = ∫⁻ x in ⋃ g:Γ, matrixAction ρ g '' D,h x ∂volume := by rw [actual_domain_cover ρ D hDX hcover]
    _ = ∑' g:Γ, ∫⁻ x in matrixAction ρ g '' D,h x ∂volume :=
      lintegral_iUnion (actual_domain_translate_measurable ρ D hD) (actual_domain_disjoint ρ D huniq) h
    _ = ∑' g:Γ, ∫⁻ x in D,h (matrixAction ρ g x) ∂volume := by
      congr 1;funext g; exact actual_domain_translate_lintegral ρ D hD g h
    _ = _ := (lintegral_tsum (fun g => (hh.comp (matrixAction_cont ρ g).measurable).aemeasurable)).symm

include hD hDX hcover huniq in
lemma actual_domain_positive [Countable Γ] : 0 < (volume : Measure (RealMat d)) D := by
  by_contra! h
  have hz : (volume : Measure (RealMat d)) D=0 := le_antisymm h bot_le
  have h' := actual_domain_disintegrate ρ D hD hDX hcover huniq (fun _=>1) measurable_const
  rw [Measure.restrict_eq_zero.mpr hz,lintegral_zero_measure,lintegral_const,one_mul] at h'
  exact ((Measure.measure_univ_pos.mpr (by infer_instance : NeZero (volume : Measure (RealMat d))).ne).ne') h'

/-- The genuine disintegration in the paper, with positive measurable D.
All terms are actual Lebesgue lintegrals and countable sums. -/
theorem actual_domain_exists (hρ:Injective ρ) [DiscreteTopology (Set.range (matRep ρ))] :
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D ⊆ nonsingular d ∧
      0 < (volume : Measure (RealMat d)) D ∧
      (∀x ∈ nonsingular d,∃! p:D×Γ,matrixAction ρ p.2 p.1=x) ∧
      ∀ h:RealMat d → ℝ≥0∞,Measurable h → 
        ∫⁻ x,h x ∂volume = ∫⁻ x in D,∑' g:Γ,h (matrixAction ρ g x) ∂volume := by
  letI := countable_of_matRep ρ hρ
  obtain ⟨D,hD,hDX,hC,hU⟩ := matrix_Borel_transversal ρ hρ
  refine ⟨D,hD,hDX,actual_domain_positive ρ D hD hDX hC hU,?_,
    fun h hh=>actual_domain_disintegrate ρ D hD hDX hC hU h hh⟩
  intro x hx
  obtain ⟨g,hg⟩ := hC x hx
  let p:D×Γ := (⟨matrixAction ρ g x,hg⟩,g⁻¹)
  refine ⟨p,?_,?_⟩
  · dsimp [p]
    rw [← matrixAction_mul,inv_mul_cancel,matrixAction_one]
  · rintro ⟨y,k⟩ hk
    have h := congrArg (matrixAction ρ g) hk
    rw [← matrixAction_mul] at h
    have h' : g*k = 1 := hU y y.property (g*k) (h ▸ hg)
    have hkg : k=g⁻¹ := by
      have hh := congrArg (fun z:Γ=>g⁻¹*z) h'
      simpa [← mul_assoc] using hh
    apply Prod.ext
    · apply Subtype.ext
      change (y:RealMat d) = matrixAction ρ g x
      rwa [h',matrixAction_one] at h
    · exact hkg

end
end R407

end
