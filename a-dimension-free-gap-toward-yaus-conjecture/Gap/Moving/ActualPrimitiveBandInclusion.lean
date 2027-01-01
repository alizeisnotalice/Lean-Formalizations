module

public import Gap.Moving.ActualPrimitiveValue
public import Gap.Moving.ActualScalePrimitive
public import Gap.Angular.SingleWeightTimeChoice

@[expose] public noncomputable section

open MeasureTheory Set

namespace YauGap.Moving

/-- Each fixed band for the logarithmic primitive lies in a fixed enlarged
band for the original positive scale. The time cutoff is selected before
the dimension, stress, and input data. -/
theorem actual_primitive_band_inclusion {ε c C : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
        (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
        {s b M : ℝ} (_hs : 0 < s) (_hb : 0 ≤ b) (_hM : 0 ≤ M)
        (u q : RoundDomain n) (_hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
        (_hq₀ : weightedH2Value p q ≠ 0)
        (_hu : ∀ᵐ y ∂weighted ρ, max
          (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
          (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
        {t : ℝ} (_ht : t ∈ Ioc 0 T₀) {x : Amb n} (_hx : ‖x‖ = Real.sqrt n),
      let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
      scalePrimitive v t x/s ∈ Icc c C → v t x/s ∈ Icc (c/4) (96*C) := by
  have hC := hc.trans_le hcc
  obtain ⟨T₀,hT₀,hTime⟩ := YauGap.Geometry.exists_single_weight_short_time hε hC
  refine ⟨T₀,hT₀,?_⟩
  intro n hn ρ A p pair s b M hs hb hM u q hq hq₀ hu t ht x hx v hBand
  obtain ⟨_,hTU,_,hShort,_⟩ := hTime t ht.1 ht.2
  have hLower : v t x/96 ≤ scalePrimitive v t x :=
    (actual_primitive_value_budget hn p pair hs hε hb hM u q hq hq₀ hu ht.1 hTU hx).2.2
  have hVBound : scalePrimitive v t x ≤ C*s := (div_le_iff₀ hs).mp hBand.2
  have hU : v t x ≤ (96*C)*s := by linarith only [hLower,hVBound]
  have hSmall : (96*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    have he : 1 ≤ Real.exp 1920000 := Real.one_le_exp (by norm_num)
    have hCoeff : 96*C ≤ (1536*C)*Real.exp 1920000 := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) he)
      linarith only [hC]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCoeff (by norm_num)) (pow_nonneg ht.1.le _)).trans hShort
  have hActive : v t x ≤ scaleCeiling s t/(2^52:ℝ) := by
    unfold scaleCeiling
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2^52)).mpr
    apply (le_div_iff₀ (pow_pos ht.1 48)).mpr
    calc
      v t x*2^52*t^48 ≤ (96*C)*s*2^52*t^48 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hU (by norm_num)) (pow_nonneg ht.1.le _)
      _ = s*((96*C)*2^52*t^48) := by ring
      _ ≤ s := mul_le_of_le_one_right hs.le hSmall
  have hUpper : scalePrimitive v t x ≤ 4*v t x :=
    (actual_scale_primitive_active hn p pair hs hε hb hM u q hq hq₀ hu ht.1 hTU hx hActive).2.2.2
  have hVLow : c*s ≤ scalePrimitive v t x := (le_div_iff₀ hs).mp hBand.1
  exact ⟨(le_div_iff₀ hs).mpr (by linarith only [hUpper,hVLow]),(div_le_iff₀ hs).mpr hU⟩

end YauGap.Moving
