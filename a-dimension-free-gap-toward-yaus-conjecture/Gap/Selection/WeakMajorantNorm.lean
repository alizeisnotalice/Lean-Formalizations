module

public import Gap.Selection.WeakMajorantHeat

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

theorem weakMajorant_p_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
      SmoothPair ρ A → ∀ (ν : Measure (Amb n)) [IsFiniteMeasure ν],
      (∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) → WeakMajorant ν A → ν.real univ ≤ 25/9 →
      ∀ p ≥ 2, heatRealPNorm n p (firstVariationDensity ν 1) ≤ C*p^(7/8 : ℝ) := by
  let B := Real.sqrt 2 * Real.exp (3/2)
  have hB : 0 ≤ B := by positivity
  refine ⟨2*(B^3*(25/9)),by positivity,?_⟩
  intro n hn ρ A hPair ν hFinite hν hGen hMass p hp
  have hn₀ : 0 < n := by omega
  let W := firstVariationDensity ν 1
  have hW : ContDiff ℝ ∞ W := firstVariationDensity_smooth hn₀ hν zero_lt_one
  have hWpos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W x :=
    firstVariationDensity_nonneg hn₀ hν zero_lt_one hx
  let U (r : ℝ) := heatApply (kernel n) r W
  let b := ∫ x, W x ∂round n
  let a := heatRealPNorm n 2 W
  have hapos := heatRealPNorm_nonneg 2 W
  have hb : 0 ≤ b := integral_nonneg_of_ae ((round_support n).mono fun x hx => hWpos x hx)
  have hb₁ : b ≤ 25/9 := (firstVariationDensity_mass hn₀ hν zero_lt_one).trans_le hMass
  have hU (r : ℝ) (hr : 0 ≤ r) : ContDiff ℝ ∞ (U r) :=
    round_heat_slices_contDiff (actual_heat_kernel hn₀) hW hr
  have hComp (r : ℝ) (hr : 0 ≤ r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      W x ≤ (Real.sqrt (1+r)*Real.exp ((3/2)*r)) * U r x :=
    weakMajorant_heat_compare hn₀ hPair hν hGen hx hr
  have hBoot : a ≤ B * heatRealPNorm n (3/2) W := by
    have h1 : a ≤ B * heatRealPNorm n 2 (U 1) :=
      heatRealPNorm_mono_const_mul hB hW.continuous (hU 1 zero_le_one).continuous
        (fun x hx => ⟨hWpos x hx,by
          have hh := hComp 1 zero_le_one x hx
          unfold B
          convert hh using 2 <;> norm_num⟩)
    have hNorm := Paper.one_three_halves hn (Entropy.shell_memLp hW.continuous (ENNReal.ofReal (3/2)))
    have h2 : heatRealPNorm n 2 (U 1) ≤ heatRealPNorm n (3/2) W := by
      unfold heatRealPNorm
      simpa using ENNReal.toReal_mono (Entropy.shell_memLp hW.continuous _).eLpNorm_ne_top hNorm
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hB)
  have hA : a ≤ B^3 * b := by
    by_cases ha0 : a = 0
    · rw [ha0]; positivity
    have ha : 0 < a := lt_of_le_of_ne hapos (Ne.symm ha0)
    have hI := heatRealPNorm_interpolate hW.continuous hWpos
    have h := hBoot.trans (mul_le_mul_of_nonneg_left hI hB)
    change a ≤ B*(b^(1/3:ℝ)*a^(2/3:ℝ)) at h
    have hD : a^(1/3 : ℝ) ≤ B*b^(1/3 : ℝ) := by
      apply (le_of_mul_le_mul_right · (Real.rpow_pos_of_pos ha (2/3:ℝ)))
      rw [← Real.rpow_add ha,show (1/3:ℝ)+2/3=1 by norm_num,Real.rpow_one,mul_assoc]
      exact h
    have hPow (x : ℝ) (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
      calc
        _ = x^((1/3:ℝ)*(3:ℕ)) := by
          exact (Real.rpow_mul_natCast hx (1/3:ℝ) 3).symm
        _ = x := by rw [show (1/3:ℝ)*(3:ℕ) = 1 by norm_num,Real.rpow_one]
    have hD₃ := pow_le_pow_left₀ (Real.rpow_nonneg ha.le (1/3:ℝ)) hD 3
    rw [hPow a ha.le,mul_pow,hPow b hb] at hD₃
    exact hD₃
  let l := Real.log (p-1)/2
  let c := Real.sqrt (1+l)*Real.exp ((3/2)*l)
  have hl : 0 ≤ l := (heatMajorant_scalar_growth hp).1
  have hc : 0 ≤ c := by unfold c; positivity
  have hGp : c ≤ 2*p^(7/8 : ℝ) := (heatMajorant_scalar_growth hp).2
  have htEq : 1+((2:ℝ)-1)*Real.exp (2*l) = p := by
    have he : 2*l = Real.log (p-1) := by unfold l; ring
    rw [he,Real.exp_log (by linarith only [hp])]
    ring
  have hCont := (Paper.lemma_3_1 hn).2 2 (by norm_num) W (Entropy.shell_memLp hW.continuous _) l hl
  rw [htEq] at hCont
  have hNorm : heatRealPNorm n p (U l) ≤ a :=
    ENNReal.toReal_mono (Entropy.shell_memLp hW.continuous _).eLpNorm_ne_top hCont
  have h1 := heatRealPNorm_mono_const_mul (p := p) hc hW.continuous (hU l hl).continuous
    (fun x hx => ⟨hWpos x hx,hComp l hl x hx⟩)
  calc
    _ ≤ c*heatRealPNorm n p (U l) := h1
    _ ≤ c*a := mul_le_mul_of_nonneg_left hNorm hc
    _ ≤ c*(B^3*(25/9)) := mul_le_mul_of_nonneg_left
      (hA.trans (mul_le_mul_of_nonneg_left hb₁ (pow_nonneg hB _))) hc
    _ ≤ (2*p^(7/8:ℝ))*(B^3*(25/9)) := mul_le_mul_of_nonneg_right hGp (by positivity)
    _ = _ := by ring

end YauGap.Selection
