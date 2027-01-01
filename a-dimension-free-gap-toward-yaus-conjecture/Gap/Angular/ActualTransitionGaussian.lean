module

public import Gap.Angular.MovingDualTransition
public import Gap.Angular.ActualSingleMovingHeatLevel

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

/-- The transition mass can be nonzero only where the logarithmic band is
far enough to gain any fixed power of the outer time in the W12 Gaussian. -/
theorem actual_transition_band_gaussian {a B P : ℝ} (ha : 0 < a) (hP : 0 ≤ P) :
    ∃ C > 0, ∀ {n : ℕ} (v : Amb n → ℝ) (W : Amb n → ℝ) (μ : Measure (Amb n))
      {s t z : ℝ}, 0 < s → 0 < t → t ≤ 1 → 0 ≤ z → z ≤ t^(-(1/12:ℝ)) → ∀ j : ℤ,
      let S := v ⁻¹' Icc ((2:ℝ)^(j-3)*s) ((2:ℝ)^(j+3)*s)
      let T := v ⁻¹' Icc (s/t^18) (2*(s/t^18))
      let m := ∫ x in S∩T,W x ∂μ
      let d := max 0 (|(j:ℝ)| * Real.log 2-B-144*Real.log (1+z))
      Real.exp (-a*d^2)*Real.sqrt m ≤ C*t^P*Real.sqrt m := by
  obtain ⟨C,hC,hGauss⟩ := moving_dual_transition_gaussian_power (C₀ := B+3*Real.log 2) ha hP
  refine ⟨C,hC,?_⟩
  intro n v W μ s t z hs ht ht₁ hz hzT j S T m d
  by_cases hS : (S∩T).Nonempty
  · obtain ⟨x,hxS,hxT⟩ := hS
    have h₁ : s/t^18 ≤ (2:ℝ)^(j+3)*s := hxT.1.trans hxS.2
    have h₂ : (t^18)⁻¹ ≤ (2:ℝ)^(j+3) := by
      apply le_of_mul_le_mul_right _ hs
      simpa only [div_eq_mul_inv,mul_comm] using h₁
    have hlogT := Real.log_le_log (by positivity : 0 < (t^18)⁻¹) h₂
    rw [Real.log_inv,Real.log_pow,Real.log_zpow,Int.cast_add,Int.cast_ofNat,Nat.cast_ofNat] at hlogT
    have hX : 18*(-Real.log t) ≤ |(j:ℝ)| * Real.log 2+3*Real.log 2 := by
      have hb := mul_le_mul_of_nonneg_right (le_abs_self (j:ℝ)) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
      nlinarith only [hlogT,hb]
    have hE := hGauss ht ht₁ hz hzT hX
    have he : |(j:ℝ)| * Real.log 2+3*Real.log 2-(B+3*Real.log 2)-144*Real.log (1+z) =
        |(j:ℝ)| * Real.log 2-B-144*Real.log (1+z) := by ring
    rw [he] at hE
    exact mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg m)
  · have hE : S∩T = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    have hM : m = 0 := by unfold m; rw [hE,setIntegral_empty]
    rw [hM,Real.sqrt_zero,mul_zero,mul_zero]

end YauGap.Geometry
