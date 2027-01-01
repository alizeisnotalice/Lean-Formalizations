module

public import Gap.Recovery.RecoveryAnnulusBracket

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint
open scoped ENNReal

/-- Restricting the physical forward heat budget to a smaller time
retains the same radius and dimension normalization. -/
theorem recovery_forward_density_short_fraction {n : ℕ}
    (μ : Measure (Amb n)) {s t D u w : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D) (hu : 0 ≤ u) (hu₁ : u ≤ 1/2)
    (hw : w ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hHeat : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      (∫ z,kernel n l y z ∂μ) ≤ (D*s/t)*(t/l)^(51/100 : ℝ)) :
    (∫ y,kernel n (u*t+w/3) x y ∂μ) ≤
      (D*(3:ℝ)^(51/100 : ℝ)*s/t)*(u+w/t)^(-(51/100) : ℝ) := by
  let l := u*t+w/3
  have hl : 0 < l := add_pos_of_nonneg_of_pos (mul_nonneg hu ht.le) (div_pos hw.1 (by norm_num))
  have hl₁ : l ≤ t := by
    unfold l
    nlinarith only [mul_le_mul_of_nonneg_right hu₁ ht.le,hw.2,ht.le]
  have hBase : 0 < u+w/t := add_pos_of_nonneg_of_pos hu (div_pos hw.1 ht)
  have he : t/l ≤ 3/(u+w/t) := by
    apply (div_le_div_iff₀ hl hBase).2
    unfold l
    have hEq : t*(u+w/t) = t*u+w := by field_simp
    rw [hEq]
    nlinarith only [mul_nonneg hu ht.le]
  refine (hHeat l ⟨hl,hl₁⟩ x hx).trans ?_
  have hPow := Real.rpow_le_rpow (div_nonneg ht.le hl.le) he (by norm_num : (0:ℝ) ≤ 51/100)
  refine (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ D*s/t)).trans_eq ?_
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 3) hBase.le,Real.rpow_neg hBase.le]
  ring

theorem recovery_forward_density_annulus_fraction {n : ℕ}
    (μ : Measure (Amb n)) {s t D u w : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hD : 0 ≤ D) (hu : 0 ≤ u) (hu₁ : u ≤ 1/4)
    (hw : w ∈ Icc t ((1+u)*t)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    (hHeat : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
      (∫ z,kernel n l y z ∂μ) ≤ (D*s/t)*(t/l)^(51/100 : ℝ)) :
    (∫ y,kernel n (u*t+w/3) x y ∂μ) ≤ D*(3:ℝ)^(51/100 : ℝ)*s/t := by
  let l := u*t+w/3
  have hl : 0 < l := add_pos_of_nonneg_of_pos (mul_nonneg hu ht.le)
    (div_pos (ht.trans_le hw.1) (by norm_num))
  have hl₁ : l ≤ t := by
    unfold l
    nlinarith only [mul_le_mul_of_nonneg_right hu₁ ht.le, hw.2,ht.le]
  have hd : t/l ≤ 3 := by
    apply (div_le_iff₀ hl).2
    unfold l
    nlinarith only [hw.1,mul_nonneg hu ht.le]
  refine (hHeat l ⟨hl,hl₁⟩ x hx).trans ?_
  have hPow := Real.rpow_le_rpow (div_nonneg ht.le hl.le) hd (by norm_num : (0:ℝ) ≤ 51/100)
  exact (mul_le_mul_of_nonneg_left hPow (by positivity : 0 ≤ D*s/t)).trans_eq (by ring)

end YauGap.Recovery
