module

public import Gap.Angular.MarkovMaskDensity
public import Gap.Angular.MaskResolventGap

open InnerProductSpace
open scoped InnerProductSpace

@[expose] public section

namespace YauGap

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem symmetric_twoP_sub_normSq (P : H →L[ℝ] H) (hP : P.IsSymmetric) (u : H) :
    ‖(2 : ℝ) • P u-u‖^2 =
      ‖u‖^2 - 4*⟪u,P u⟫_ℝ + 4*⟪u,P (P u)⟫_ℝ := by
  have hps : ⟪P u,P u⟫_ℝ = ⟪u,P (P u)⟫_ℝ := hP u (P u)
  rw [norm_sub_sq_real,norm_smul,mul_pow,real_inner_smul_left,
    ← real_inner_self_eq_norm_sq (P u),hps,real_inner_comm (P u) u]
  norm_num only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

theorem symmetric_twiceP_minusId (P : H →L[ℝ] H) (a u : H) :
    ⟪a,(2 : ℝ) • P ((2 : ℝ) • P u - u) - ((2 : ℝ) • P u - u)⟫_ℝ =
      ⟪a,u⟫_ℝ - 4*⟪a,P u⟫_ℝ + 4*⟪a,P (P u)⟫_ℝ := by
  simp only [map_sub,map_smul,inner_sub_right,real_inner_smul_right]
  ring

theorem dyadic_mass_error_of_pairings (P : H →L[ℝ] H) (hP : P.IsSymmetric)
    (hNorm : ∀ u, ‖P u‖ ≤ ‖u‖) (S : Finset ι) (z : ι → H) (a aS : H) (ε : ℝ)
    (hMass : (∑ l ∈ S, ‖z l‖^2) = ⟪aS,a⟫_ℝ)
    (hFirst : |(∑ l ∈ S, ⟪z l,P (z l)⟫_ℝ) - ⟪aS,P a⟫_ℝ| ≤ ε)
    (hSecond : |(∑ l ∈ S, ⟪z l,P (P (z l))⟫_ℝ) - ⟪aS,P (P a)⟫_ℝ| ≤ ε) :
    (∑ l ∈ S, ‖(2 : ℝ) • P (z l) - z l‖^2) ≤ 3*‖aS‖*‖(2 : ℝ) • P a-a‖ + 8*ε := by
  let w := (2 : ℝ) • P a-a
  have hW : ‖(2 : ℝ) • P w - w‖ ≤ 3*‖w‖ := by
    calc
      _ ≤ ‖(2 : ℝ) • P w‖+‖w‖ := norm_sub_le .. 
      _ ≤ _ := by
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith only [hNorm w]
  have hB : ⟪aS,(2 : ℝ) • P w - w⟫_ℝ ≤ 3*‖aS‖*‖w‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_eq (by ring))
  have hF := (abs_le.mp hFirst).1
  have hS := (abs_le.mp hSecond).2
  have hE := symmetric_twiceP_minusId P aS a
  change ⟪aS,(2 : ℝ) • P w-w⟫_ℝ = _ at hE
  simp only [symmetric_twoP_sub_normSq P hP,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hMass]
  linarith only [hB,hF,hS,hE]

end YauGap
