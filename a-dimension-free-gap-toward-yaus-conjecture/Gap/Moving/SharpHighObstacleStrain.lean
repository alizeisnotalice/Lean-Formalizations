module

public import Gap.Moving.SharpHighCutoff
public import Gap.Moving.ObstacleLinkedBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace NNReal

namespace YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def sharpHighObstacleGradient (s t b : ℝ) (p : RoundDensityBounds ρ) (u : RoundDomain n)
    (v : Amb n → ℝ) (x : Amb n) : Amb n :=
  sharpHighMovingCutoff s t v x • obstacleWeightedGrad b p u x +
    obstacleWeight b (weightedH2Value p u) x • gradS (sharpHighMovingCutoff s t v) x

def sharpHighObstacleStrain (s t b : ℝ) (p : RoundDensityBounds ρ) (A : Amb n → End n)
    (u : RoundDomain n) (v : Amb n → ℝ) (x : Amb n) : ℝ :=
  let d := sharpHighObstacleGradient s t b p u v x
  ⟪A x d,d⟫_ℝ/obstacleWeight b (weightedH2Value p u) x

private theorem stress_quadratic_add_le {x e f : Amb n} (hA : Admissible x (A x)) :
    ⟪A x (e+f),e+f⟫_ℝ ≤ 2*⟪A x e,e⟫_ℝ+2*⟪A x f,f⟫_ℝ := by
  have hp := hA.2.2.1 (e-f)
  simp only [map_add,inner_add_left,inner_add_right] at ⊢
  simp only [map_sub,inner_sub_left,inner_sub_right] at hp
  linarith only [hp]

/-- Strain of the omitted high-weight piece, with a uniform scale constant
and the original common denominator (W) on the positive set. -/
theorem sharpHighObstacleStrain_le {s t b : ℝ} (p : RoundDensityBounds ρ) (u : RoundDomain n)
    {v : Amb n → ℝ} {x : Amb n} {J : ℝ} (hA : Admissible x (A x))
    (hg : ‖gradS (sharpHighMovingCutoff s t v) x‖ ≤ J) :
    0 ≤ sharpHighObstacleStrain s t b p A u v x ∧
      sharpHighObstacleStrain s t b p A u v x ≤
        2*obstacleRelativeEnergy b p A u x+2*obstacleWeight b (weightedH2Value p u) x*J^2 := by
  let W := obstacleWeight b (weightedH2Value p u) x
  let d := obstacleWeightedGrad b p u x
  let χ := sharpHighMovingCutoff s t v x
  let g := gradS (sharpHighMovingCutoff s t v) x
  have hW : 0 ≤ W := obstacleWeight_nonneg _ _ _
  have hχ : χ ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc (s/t^18) (v x)
  have hχ₂ : χ^2 ≤ 1 := pow_le_one₀ hχ.1 hχ.2
  have hJ : 0 ≤ J := (norm_nonneg g).trans hg
  constructor
  · exact div_nonneg (hA.2.2.1 _) hW
  · change ⟪A x (χ • d+W • g),χ • d+W • g⟫_ℝ/W ≤ _
    change _ ≤ 2*(⟪A x d,d⟫_ℝ/W)+2*W*J^2
    by_cases hW₀ : W = 0
    · simp [hW₀]
    · have hWp := lt_of_le_of_ne hW (Ne.symm hW₀)
      apply (div_le_iff₀ hWp).mpr
      have he := stress_quadratic_add_le hA (e := χ • d) (f := W • g)
      simp only [map_smul,real_inner_smul_left,real_inner_smul_right] at he
      have hQd := mul_le_of_le_one_left (hA.2.2.1 d) hχ₂
      have hQg := (hA.2.2.2.1 g).trans (pow_le_pow_left₀ (norm_nonneg _) hg 2)
      have hQ := mul_le_mul_of_nonneg_left hQg (sq_nonneg W)
      have he' : (2*(⟪A x d,d⟫_ℝ/W)+2*W*J^2)*W =
          2*⟪A x d,d⟫_ℝ+2*W^2*J^2 := by field_simp [hW₀]
      rw [he']
      nlinarith only [he,hQd,hQ]

end YauGap.Moving
