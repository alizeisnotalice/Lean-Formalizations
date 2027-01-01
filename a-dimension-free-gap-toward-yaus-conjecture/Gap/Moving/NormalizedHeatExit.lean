module

public import Gap.Moving.BoundedHeatExit

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace YauGap.Moving

open YauGap.Heat

/-- Express the first-exit estimate in the normalized short-time scale
`(t/l)^(3/4)` used for the quartic obstacle. -/
theorem measureHeat_normalized_exit {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A L : ℝ} (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΛ : 8 ≤ B^2/(2048*D))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ A*(t/l)^(3/4 : ℝ))
    (hσL : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ C})
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 8*A*(t/s)^(3/4 : ℝ)*Real.exp (-(B^2*t/(2048*D*s))) := by
  let P := (t/s)^(3/4 : ℝ)
  have ht := hs.trans_le hst
  have hP : 0 ≤ P := Real.rpow_nonneg (div_nonneg ht.le hs.le) _
  have hΛ' : 8 ≤ B^2*t/(2048*D*s) := by
    have he : B^2*t/(2048*D*s) = (B^2/(2048*D))*(t/s) := by ring
    rw [he]
    exact hΛ.trans (le_mul_of_one_le_right (by positivity) ((one_le_div hs).mpr hst))
  have hF' (k : ℕ) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ (dyadicHeatTime s k) y ≤ (A*P)*(2 : ℝ)^k := by
    have hp : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hd : dyadicHeatTime s k ∈ Ioc 0 t :=
      ⟨dyadicHeatTime_positive hs k,(div_le_self hs.le hp).trans hst⟩
    have he : t/dyadicHeatTime s k = (t/s)*2^k := by
      rw [dyadicHeatTime,div_div_eq_mul_div]
      ring
    have hb := hF _ hd y hy
    rw [he,Real.mul_rpow (div_nonneg ht.le hs.le) (by positivity)] at hb
    have hpow : ((2 : ℝ)^k)^(3/4 : ℝ) ≤ (2 : ℝ)^k := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (3/4:ℝ) ≤ 1)
    exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hP))
  have he := measureHeat_restricted_gaussian_exit hn hσ hg hD hB hs hst (mul_nonneg hA hP) hL hΛ'
    hTail hF' hσL hx hxB
  exact he.trans_eq (by dsimp [P]; ring)

end YauGap.Moving
