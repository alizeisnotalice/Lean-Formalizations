module

public import R551.Factor
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace R551

open scoped InnerProductSpace

open scoped Matrix ComplexOrder BigOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Gram matrix after subtracting the rank-one matrix of a proposed datum. -/
def gramDefect (u : ι → E) (a : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => ⟪u i, u j⟫_ℂ - a i * star (a j)

theorem gramDefect_posSemidef_iff (u : ι → E) (a : ι → ℂ) :
    (gramDefect u a).PosSemidef ↔ gramFeasible u a := by
  classical
  have hkernel (c : ι → ℂ) :
      star c ⬝ᵥ (gramDefect u a *ᵥ c) =
        ⟪analysisVector u c, analysisVector u c⟫_ℂ -
          star (coefficientPairing (fun i => star (a i)) c) *
            coefficientPairing (fun i => star (a i)) c := by
    simp only [gramDefect, dotProduct, Matrix.mulVec, Pi.star_apply, analysisVector,
      coefficientPairing, sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_sum,
      star_mul, star_star]
    simp only [Finset.mul_sum, Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, star_sum, star_mul, star_star]
    congr 1
    · conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (starRingEnd ℂ) (c i) * (_ * _) = _
      ring
    · conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
  have hj (c : ι → ℂ) :
      0 ≤ star c ⬝ᵥ (gramDefect u a *ᵥ c) ↔
        ‖coefficientPairing (fun i => star (a i)) c‖ ≤ ‖analysisVector u c‖ := by
    rw [hkernel, inner_self_eq_norm_sq_to_K]
    change 0 ≤ (‖analysisVector u c‖ : ℂ) ^ 2 - (starRingEnd ℂ) (coefficientPairing (fun i => star (a i)) c) * _ ↔ _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact RCLike.ofReal_nonneg.trans
      (sub_nonneg.trans (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · exact fun hp c => (hj c).mp (hp.2 c)
  · intro hp
    refine ⟨?_, fun c => (hj c).mpr (hp c)⟩
    ext i j
    simp only [Matrix.conjTranspose_apply, gramDefect, star_sub, star_mul, star_star]
    rw [show star ⟪u j, u i⟫_ℂ = ⟪u i, u j⟫_ℂ from inner_conj_symm _ _]

end R551
