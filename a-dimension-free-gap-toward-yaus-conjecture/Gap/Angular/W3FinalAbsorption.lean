module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace YauGap.Geometry

/-- Close the single-weight W19 inequality with the W11 replacement
and the signed angular W20 budget. -/
theorem w3_final_absorption {E Ihat Irot D e r B C k : ℝ}
    (hE : 0 ≤ E) (hk : 0 ≤ k)
    (hC : 0 ≤ C) (hR : 0 ≤ r)
    (hKept : Ihat ≤ E)
    (hW11 : Ihat ≤ (1+(1/6400:ℝ))*Irot+r*k)
    (hW19 : (1/1600:ℝ)*E ≤ Ihat+D+e*k)
    (hW20 : Irot+D ≤ B*k+C*Real.sqrt k*Real.sqrt (k+E)) :
    E ≤ (3200*(e+r+B+C+1600*C^2))*k := by
  have hRep : Ihat ≤ Irot+(1/6400:ℝ)*E+r*k := by
    rcases le_or_gt Irot Ihat with hh|hh
    · linarith only [hW11,hh,hKept]
    · linarith only [hh,hE,mul_nonneg hR hk]
  have hc : (0:ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
  have he : (0:ℝ) ≤ Real.sqrt E := Real.sqrt_nonneg _
  have hQ : Real.sqrt (k+E) ≤ Real.sqrt k+Real.sqrt E := by
    apply le_of_sq_le_sq _ (add_nonneg hc he)
    rw [Real.sq_sqrt (add_nonneg hk hE),add_sq,Real.sq_sqrt hk,Real.sq_sqrt hE]
    nlinarith only [mul_nonneg hc he]
  have hR₁ : C*Real.sqrt k*Real.sqrt (k+E) ≤ C*k+C*Real.sqrt k*Real.sqrt E := by
    refine (mul_le_mul_of_nonneg_left hQ (mul_nonneg hC hc)).trans_eq ?_
    rw [mul_add,mul_assoc C (Real.sqrt k) (Real.sqrt k),← sq,Real.sq_sqrt hk]
  have hR₂ : C*Real.sqrt k*Real.sqrt E ≤ 1600*C^2*k+(1/6400:ℝ)*E := by
    have h := sq_nonneg ((40*C)*Real.sqrt k-Real.sqrt E/80)
    have hI : (40*C*Real.sqrt k)^2 = 1600*C^2*k := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hk]
      norm_num
    rw [sub_sq,hI,div_pow,Real.sq_sqrt hE] at h
    nlinarith only [h]
  linarith only [hW19,hW20,hRep,hR₁,hR₂]

end YauGap.Geometry
