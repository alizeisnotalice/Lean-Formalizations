module

public import Gap.Angular.RotationPolynomialEvolution
public import Gap.Angular.ZonalRotationGenerator
public import Mathlib.Data.Nat.Choose.Sum

open InnerProductSpace
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H] [Fintype ι] [DecidableEq ι] [Nonempty ι]

local notation "Γ" => unitary (H →L[ℝ] H)

theorem rotationInner_eq_sum_coordinates (b : OrthonormalBasis ι ℝ H) (x y : H) (g : Γ) :
    ⟪x, (g : H →L[ℝ] H) y⟫ = ∑ p : ι × ι,
      (⟪b p.1,x⟫ * ⟪b p.2,y⟫) * rotationMatrixHom b g p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  simp only [rotationMatrixHom_apply]
  conv_lhs =>
    rw [← b.sum_repr' y, map_sum]
    simp only [map_smul,inner_sum,real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_lhs => rw [← real_inner_comm x _, ← b.sum_inner_mul_inner ((g : H →L[ℝ] H) (b j)) x]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) _]
  ring

theorem rotationInnerPower_mem_polynomial (b : OrthonormalBasis ι ℝ H) (x y : H) (k : ℕ) :
    (fun (g : Γ) ↦ ⟪x, (g : H →L[ℝ] H) y⟫ ^ k) ∈ RotationPolynomial b := by
  let w (p : ι × ι) : ℝ := ⟪b p.1,x⟫ * ⟪b p.2,y⟫
  let f (p : Fin k → ι × ι) : Γ → ℝ := fun g ↦ ∏ a, rotationMatrixHom b g (p a).1 (p a).2
  have hf (p : Fin k → ι × ι) : f p ∈ RotationPolynomial b := by
    let row : Fin k → ι := fun j ↦ (p j).1
    let col : Fin k → ι := fun j ↦ (p j).2
    exact rotationPolynomial_coeff b k (matrixEntryCLM row col)
  have he : (fun (g : Γ) ↦ ⟪x, (g : H →L[ℝ] H) y⟫ ^ k) =
      ∑ p : Fin k → ι × ι, (∏ a, w (p a)) • f p := by
    funext g
    rw [rotationInner_eq_sum_coordinates b, Fintype.sum_pow, Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,f,w,Finset.prod_mul_distrib]
  rw [he]
  exact Submodule.sum_mem _ (fun p _ ↦ Submodule.smul_mem _ _ (hf p))

namespace Heat

theorem zonePower_mem_polynomial (n : ℕ) (x y : Amb n) (j : ℕ) :
    (fun (g : RoundRotationGroup n) ↦ power n j (coord x ((g : End n) y))) ∈ RotationPolynomial (basis n) := by
  let c (k : ℕ) := scale n j * (1/2:ℝ)^(j-k) * (j.choose k : ℝ)
  let f (k : ℕ) := fun (g : RoundRotationGroup n) ↦ ⟪axis x,(g : End n) y⟫^k
  have he : (fun (g : RoundRotationGroup n) ↦ power n j (coord x ((g : End n) y))) =
      ∑ k ∈ Finset.range (j+1), c k • f k := by
    funext g
    rw [power,coord,add_comm,add_pow,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [c,f,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.sum_mem _ (fun k _ ↦ Submodule.smul_mem _ _ (rotationInnerPower_mem_polynomial (basis n) (axis x) y k))

end Heat

end YauGap
