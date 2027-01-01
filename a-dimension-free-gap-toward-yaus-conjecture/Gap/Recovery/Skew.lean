module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory
open scoped BigOperators

/-- Full Hilbert contraction in an orthonormal frame. In particular, an
antisymmetric tensor is counted on both slots, as in (M.2). -/
def tensorPair {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ j, U i j * V i j

def tensorSq {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) : ℝ :=
  tensorPair U U

def symPart {ι : Type*} (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (U i j + U j i) / 2

def skewPart {ι : Type*} (U : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => (U i j - U j i) / 2

theorem tensorSq_sym_sub_skew {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) :
    tensorSq (symPart U) - tensorSq (skewPart U) = tensorPair U U.transpose := by
  simp only [tensorSq, tensorPair, ← Finset.sum_sub_distrib, symPart, skewPart,
    Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tensorSq_smul_add {ι : Type*} [Fintype ι] (s : ℝ) (U V : Matrix ι ι ℝ) :
    tensorSq (s • U + V) =
      s ^ 2 * tensorSq U + 2 * s * tensorPair U V + tensorSq V := by
  simp only [tensorSq, tensorPair, Finset.mul_sum, ← Finset.sum_add_distrib,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tensorPair_symPart_of_symm {ι : Type*} [Fintype ι]
    (U V : Matrix ι ι ℝ) (hV : V.IsSymm) :
    tensorPair (symPart U) V = tensorPair U V := by
  have hswap : (∑ i, ∑ j, U j i * V i j) = tensorPair U V := by
    rw [Finset.sum_comm]
    unfold tensorPair
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hV.apply j i]
  calc
    tensorPair (symPart U) V = (tensorPair U V + ∑ i, ∑ j, U j i * V i j) / 2 := by
      simp only [tensorPair, div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      unfold symPart
      ring
    _ = tensorPair U V := by rw [hswap]; ring

/-- The two integrated inputs are the Ricci commutation identity and
integration by parts for the product with the symmetric tensor. This version
of the algebraic step in (M.2) can be applied in any measurable orthonormal
frame once those identities have been proved for the chosen connection. -/
theorem skewGradient_from_ricci_and_green
    {M ι : Type*} [MeasurableSpace M] [Fintype ι]
    (ω : Measure M) (s : ℝ) (gradAlpha PiField : M → Matrix ι ι ℝ)
    (q αSq divTPair : M → ℝ)
    (hSym : Integrable (fun x => tensorSq (symPart (gradAlpha x))) ω)
    (hSkew : Integrable (fun x => tensorSq (skewPart (gradAlpha x))) ω)
    (hCross : Integrable (fun x => tensorPair (symPart (gradAlpha x)) (PiField x)) ω)
    (hPiSq : Integrable (fun x => tensorSq (PiField x)) ω)
    (hqSq : Integrable (fun x => q x ^ 2) ω)
    (hRicci : (∫ x, tensorPair (gradAlpha x) (gradAlpha x).transpose ∂ω) =
      s⁻¹ ^ 2 * (∫ x, q x ^ 2 ∂ω) - ∫ x, αSq x ∂ω)
    (hGreen : s * (∫ x, tensorPair (symPart (gradAlpha x)) (PiField x) ∂ω) =
      -(∫ x, q x ^ 2 ∂ω) + s * ∫ x, divTPair x ∂ω)
    (hs : s ≠ 0) :
    s ^ 2 * (∫ x, tensorSq (skewPart (gradAlpha x)) ∂ω) =
      (∫ x, tensorSq (s • symPart (gradAlpha x) + PiField x) ∂ω)
        + (∫ x, q x ^ 2 - tensorSq (PiField x) ∂ω)
        + s ^ 2 * (∫ x, αSq x ∂ω) - 2 * s * ∫ x, divTPair x ∂ω := by
  have hDifference :
      (∫ x, tensorSq (symPart (gradAlpha x)) ∂ω) -
        (∫ x, tensorSq (skewPart (gradAlpha x)) ∂ω) =
      s⁻¹ ^ 2 * (∫ x, q x ^ 2 ∂ω) - ∫ x, αSq x ∂ω := by
    rw [← integral_sub hSym hSkew]
    simpa only [tensorSq_sym_sub_skew] using hRicci
  have hExpansion :
      (∫ x, tensorSq (s • symPart (gradAlpha x) + PiField x) ∂ω) =
        s ^ 2 * (∫ x, tensorSq (symPart (gradAlpha x)) ∂ω) +
        2 * s * (∫ x, tensorPair (symPart (gradAlpha x)) (PiField x) ∂ω) +
        ∫ x, tensorSq (PiField x) ∂ω := by
    simp only [tensorSq_smul_add]
    have hSymScaled := hSym.const_mul (s ^ 2)
    have hCrossScaled := hCross.const_mul (2 * s)
    have hSum := hSymScaled.add hCrossScaled
    change Integrable (fun x => s ^ 2 * tensorSq (symPart (gradAlpha x)) +
      2 * s * tensorPair (symPart (gradAlpha x)) (PiField x)) ω at hSum
    rw [integral_add hSum hPiSq, integral_add hSymScaled hCrossScaled,
      integral_const_mul, integral_const_mul]
  rw [hExpansion, integral_sub hqSq hPiSq]
  have hInverse : s ^ 2 * (s⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hs, one_pow]
  have hScaled := congrArg (fun r : ℝ => s ^ 2 * r) hDifference
  simp only [mul_sub, ← mul_assoc, hInverse, one_mul] at hScaled
  linear_combination -hScaled - 2 * hGreen

end YauGap.Recovery
