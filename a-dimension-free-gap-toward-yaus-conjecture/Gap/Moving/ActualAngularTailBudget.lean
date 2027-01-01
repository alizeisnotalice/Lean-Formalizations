module

public import Gap.Moving.ActualAngularMaskedBound
public import Gap.Moving.ActualBandHeatMoments
public import Gap.Moving.ActualScoreAngleBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter Function
open scoped ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Selection YauGap.Geometry YauGap.Comparison

/-- The omitted large heat times have exactly Pareto mass (t^8). -/
theorem moving_heat_density_tail {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (∫⁻ l in Ioi (cutoffTime t), ENNReal.ofReal (movingHeatTimeDensity t l)) =
      ENNReal.ofReal (t^8) := by
  have hL := cutoffTime_ge ht ht₁
  have hP : Measurable (fun l : ℝ => ENNReal.ofReal (timeKernel t l/l)) := by
    apply ENNReal.measurable_ofReal.comp
    unfold timeKernel
    fun_prop
  calc
    _ = ∫⁻ l in Ioi (cutoffTime t), ENNReal.ofReal 96*ENNReal.ofReal (timeKernel t l/l) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
      have hl₀ := ht.trans_le (hL.trans hl.le)
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96),movingHeatTimeDensity,
        timeKernel_eq_power ht.le hl₀ (hL.trans hl.le),div_pow]
      congr 1
      rw [pow_succ l 96]
      ring
    _ = _ := by
      rw [lintegral_const_mul _ hP,tail_mellin ht ht₁,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 96)]
      ring_nf

set_option maxHeartbeats 1000000 in
/-- Both large-time angular errors in (W:3) have total logarithmic
cost of order (s times the source mass). -/
theorem actual_angular_tail_log_budget {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M c C T) (hT₁ : T ≤ 1)
    {D P : ℝ} {F H : ℝ → Amb n → ℝ} (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hW : Charge W) (hLaw : raw (ρ*W) = B.law) (m : MovingMask B D F)
    (hH : ∀ t ∈ Ioc 0 T, Charge (H t))
    (hMass : ∀ t ∈ Ioc 0 T, ((raw (ρ*H t)) univ).toReal ≤ P) :
    let I := fun t l => RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
    let J := fun t l => RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
    (∫⁻ a in Iic (Real.log T), ∫⁻ l in Ioi (cutoffTime (Real.exp a)),
      ENNReal.ofReal (movingHeatTimeDensity (Real.exp a) l*(I (Real.exp a) l+J (Real.exp a) l))) ≤
      ENNReal.ofReal (2*D*(24*C*Real.exp 1935000)*s*P*(T^7/7)) := by
  let I := fun t l => RoundNormal.angularI n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
  let J := fun t l => RoundNormal.angularIHat n hn ρ A l ((W*F t) ∘ radial n) ((H t) ∘ radial n)
  let R := 2*D*(24*C*Real.exp 1935000)*s*P
  have hR : 0 ≤ R := by
    have := B.Cpos
    have := B.hs
    dsimp only [R]
    positivity
  have hPoint (a : ℝ) (ha : a ≤ Real.log T) :
      (∫⁻ l in Ioi (cutoffTime (Real.exp a)),
        ENNReal.ofReal (movingHeatTimeDensity (Real.exp a) l*(I (Real.exp a) l+J (Real.exp a) l))) ≤
        ENNReal.ofReal (R*(Real.exp a)^7) := by
    let t := Real.exp a
    have ht : t ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp ha⟩
    have ht₁ := ht.2.trans hT₁
    have hL := cutoffTime_ge ht.1 ht₁
    have hR₁ : 0 ≤ R/t := div_nonneg hR ht.1.le
    have hP₁ : Measurable (fun l : ℝ => ENNReal.ofReal (movingHeatTimeDensity t l)) := by
      apply ENNReal.measurable_ofReal.comp
      unfold movingHeatTimeDensity
      fun_prop
    calc
      _ ≤ ∫⁻ l in Ioi (cutoffTime t), ENNReal.ofReal (R/t)*ENNReal.ofReal (movingHeatTimeDensity t l) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
        have htl := hL.trans hl.le
        have hb := actual_long_angular_tail B ht htl hW (hH _ ht) hLaw (m.bd _ ht)
        have hC := B.Cpos
        have hS := B.hs
        have hM : D*((24*C*Real.exp 1935000)*(s/t))*((raw (ρ*H t)) univ).toReal ≤
            D*((24*C*Real.exp 1935000)*(s/t))*P :=
          mul_le_mul_of_nonneg_left (hMass _ ht) (by positivity)
        have hb' : I t l+J t l ≤ R/t := by
          apply (add_le_add (hb.1.2.trans hM) (hb.2.2.trans hM)).trans_eq
          dsimp only [R]
          ring
        rw [← ENNReal.ofReal_mul hR₁,mul_comm (R/t)]
        apply ENNReal.ofReal_le_ofReal
        refine mul_le_mul_of_nonneg_left hb' ?_
        unfold movingHeatTimeDensity
        have hl₀ := ht.1.trans_le htl
        positivity
      _ = _ := by
        rw [lintegral_const_mul _ hP₁,moving_heat_density_tail ht.1 ht₁,← ENNReal.ofReal_mul hR₁]
        congr 1
        field_simp [ht.1.ne']
        rfl
  calc
    _ ≤ ∫⁻ a in Iic (Real.log T), ENNReal.ofReal (R*(Real.exp a)^7) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
      exact hPoint a ha
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hR]
      rw [lintegral_const_mul _ ((Real.continuous_exp.measurable.pow_const 7).ennreal_ofReal)]
      have h := log_time_power_lintegral (a := 7) (by norm_num) B.hT
      norm_cast at h
      rw [h,← ENNReal.ofReal_mul hR]

end YauGap.Moving
