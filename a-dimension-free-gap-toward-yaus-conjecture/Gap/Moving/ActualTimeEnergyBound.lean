module

public import Gap.Moving.ActualScaleUniformJet
public import Gap.Moving.MovingScoreCompactAverage
public import Gap.Moving.ActualCentralProfileZero

@[expose] public noncomputable section

open MeasureTheory Set Filter TensorProduct InnerProductSpace
open scoped TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery

/-- The bivector map on the true radius sphere contracts arbitrary
ambient vectors. -/
theorem norm_sphereBivector_le {n : ℕ} (hn : 0 < n) {x v : Amb n}
    (hx : ‖x‖ = Real.sqrt n) : ‖sphereBivector n x v‖ ≤ ‖v‖ := by
  have hR : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
  have hQ : ‖(Real.sqrt (n:ℝ))⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),hx,inv_mul_cancel₀ hR.ne']
  unfold sphereBivector
  exact (norm_bivector_le _ _).trans_eq (by rw [hQ,one_mul])

/-- Elementary bounds for both scalar components of the actual time
identity on the active support. -/
theorem time_energy_components_bounded {h h' t u I M S J P L : ℝ}
    (hh : h ∈ Icc (0:ℝ) 1) (hs : 0 < S) (hu : 0 < u) (ht : u ≤ t)
    (hI : |I| ≤ J) (hM : M ^ 2 ≤ P) (hd : |h'| ≤ L) :
    |h*(I+M^2/t)| ≤ J+P/u ∧
      |h*I+h'/S*M^2| ≤ J+L*P/S := by
  have htp := hu.trans_le ht
  have hP := (sq_nonneg M).trans hM
  have hDv : M^2/t ≤ P/u := (div_le_div_of_nonneg_right hM htp.le).trans
    (div_le_div_of_nonneg_left hP hu ht)
  constructor
  · rw [abs_mul,abs_of_nonneg hh.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ((abs_add_le _ _).trans ?_)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) htp.le)]
    exact add_le_add hI hDv
  · refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hh.1,abs_mul,abs_div,abs_of_pos hs,abs_of_nonneg (sq_nonneg M)]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hh.2).trans hI) ?_
    have he := mul_le_mul (div_le_div_of_nonneg_right hd hs.le) hM (sq_nonneg _)
      (div_nonneg ((abs_nonneg _).trans hd) hs.le)
    exact he.trans_eq (by ring)

end YauGap.Moving
