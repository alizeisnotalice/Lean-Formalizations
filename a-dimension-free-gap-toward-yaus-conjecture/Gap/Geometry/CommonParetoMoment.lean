module

public import Gap.Moving.MovingPareto

/-! # Fourth moment of the genuine moving-time law -/

@[expose] public noncomputable section

open Filter MeasureTheory Set YauGap.Moving
open scoped ENNReal

namespace YauGap.Geometry

theorem movingPareto_fourth {C : ℝ} (hC : 0 ≤ C) :
    movingPareto (fun z => ENNReal.ofReal (C*z^4)) = ENNReal.ofReal ((96/92:ℝ)*C) := by
  let F (z : ℝ) := (96*C)*z^(-93:ℝ)
  have hI : IntegrableOn F (Ioi (1:ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-93:ℝ)< -1) zero_lt_one).const_mul _
  have hF : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] F :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz =>
      mul_nonneg (mul_nonneg (by norm_num) hC) (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
  unfold movingPareto
  have hE : (∫⁻ z in Ioi (1:ℝ),ENNReal.ofReal (96/z^97)*ENNReal.ofReal (C*z^4)) =
      ∫⁻ z in Ioi (1:ℝ),ENNReal.ofReal (F z) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (1:ℝ)) measurableSet_Ioi] with z hz
    have hz₀ : 0 < z := zero_lt_one.trans hz
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 96/z^97)]
    congr 1
    unfold F
    rw [Real.rpow_neg hz₀.le,show (93:ℝ) = (93:ℕ) by norm_num,Real.rpow_natCast]
    have hp : z^97=z^93*z^4 := by rw [← pow_add]
    rw [hp]
    field_simp [hz₀.ne']
    <;> ring
  rw [hE,← ofReal_integral_eq_lintegral_ofReal hI hF]
  unfold F
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-93:ℝ) < -1) zero_lt_one,
    Real.one_rpow]
  congr 1
  ring

end YauGap.Geometry
