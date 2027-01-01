module

public import Gap.Selection.WeightedHeatSemigroup
public import Gap.Paper.Hyper

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Real-valued finite moment norm on the actual round probability. -/
def heatRealPNorm (n : ℕ) (p : ℝ) (f : Amb n → ℝ) :=
  (eLpNorm f (ENNReal.ofReal p) (round n)).toReal

theorem heatRealPNorm_nonneg (p : ℝ) (f : Amb n → ℝ) : 0 ≤ heatRealPNorm n p f :=
  ENNReal.toReal_nonneg

theorem heatRealPNorm_moment {p : ℝ} (hp : 0 < p) {f : Amb n → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) :
    heatRealPNorm n p f = (∫ x, f x ^ p ∂round n)^p⁻¹ := by
  have hInt : 0 ≤ ∫ x, f x ^ p ∂round n :=
    integral_nonneg_of_ae ((round_support n).mono fun x hx => Real.rpow_nonneg (hf₀ x hx) p)
  unfold heatRealPNorm
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
    (Entropy.shell_memLp hf _), ENNReal.toReal_ofReal hp.le]
  have hEq : (∫ x, ‖f x‖^p ∂round n) = ∫ x, f x^p ∂round n := by
    apply integral_congr_ae
    exact (round_support n).mono fun x hx => by
      change ‖f x‖^p = f x^p
      rw [Real.norm_of_nonneg (hf₀ x hx)]
  rw [hEq, ENNReal.toReal_ofReal (Real.rpow_nonneg hInt _)]

theorem heatRealPNorm_two {f : Amb n → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) :
    heatRealPNorm n 2 f = Real.sqrt (∫ x, f x ^ 2 ∂round n) := by
  rw [heatRealPNorm_moment (by norm_num) hf hf₀]
  simp only [Real.rpow_two, Real.sqrt_eq_rpow]
  norm_num

theorem heatRealPNorm_mono_const_mul {p c : ℝ} (hc : 0 ≤ c) {f g : Amb n → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x ∧ f x ≤ c*g x) :
    heatRealPNorm n p f ≤ c*heatRealPNorm n p g := by
  let G := c • g
  have hle := eLpNorm_mono_ae_real (p := ENNReal.ofReal p) hf.aestronglyMeasurable (g := G)
    ((round_support n).mono fun x hx => by rw [Real.norm_of_nonneg (h x hx).1]; exact (h x hx).2)
  have hG : Continuous G := hg.const_smul c
  have hN := ENNReal.toReal_mono (Entropy.shell_memLp hG (ENNReal.ofReal p)).eLpNorm_ne_top hle
  unfold heatRealPNorm
  change _ ≤ c*(eLpNorm g (ENNReal.ofReal p) (round n)).toReal
  change (eLpNorm f (ENNReal.ofReal p) (round n)).toReal ≤
    (eLpNorm (c • g) (ENNReal.ofReal p) (round n)).toReal at hN
  rw [eLpNorm_const_smul,ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg hc] at hN
  exact hN

theorem heatRealPNorm_interpolate {f : Amb n → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ f x) :
    heatRealPNorm n (3/2) f ≤
      (∫ x, f x ∂round n)^(1/3 : ℝ) * (heatRealPNorm n 2 f)^(2/3 : ℝ) := by
  let μ := round n
  let B := ∫ x, f x ∂μ
  let S := ∫ x, f x^2 ∂μ
  have hfA := (round_support n).mono (fun x hx => hf₀ x hx)
  have hB : 0 ≤ B := integral_nonneg_of_ae hfA
  have hS : 0 ≤ S := integral_nonneg fun x => sq_nonneg (f x)
  have hfI : Integrable f μ := (Smoothing.round_param n).integrable hf
  have hf₂ : Integrable (fun x => f x^2) μ := (Smoothing.round_param n).integrable (hf.pow 2)
  have hCS := (integral_sqrt_mul_sqrt μ hf₂ hfI (ae_of_all _ fun x => sq_nonneg (f x)) hfA).2
  have hEq : (∫ x, Real.sqrt (f x^2)*Real.sqrt (f x) ∂μ) = ∫ x, f x^(3/2 : ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hfA] with x hx
    change Real.sqrt (f x^2)*Real.sqrt (f x) = f x^(3/2 : ℝ)
    rw [Real.sqrt_sq hx,Real.sqrt_eq_rpow,show (3/2 : ℝ) = 1+1/2 by norm_num,
      Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num),Real.rpow_one]
  rw [hEq] at hCS
  have hJ : 0 ≤ ∫ x, f x^(3/2 : ℝ) ∂μ :=
    integral_nonneg_of_ae (hfA.mono fun x hx => Real.rpow_nonneg hx _)
  rw [heatRealPNorm_moment (by norm_num) hf hf₀, heatRealPNorm_two hf hf₀,
    show (3/2 : ℝ)⁻¹ = 2/3 by norm_num]
  change (∫ x, f x^(3/2 : ℝ) ∂μ)^(2/3 : ℝ) ≤ B^(1/3 : ℝ)*Real.sqrt S^(2/3 : ℝ)
  have he : Real.sqrt B^(2/3 : ℝ) = B^(1/3 : ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hB]
    norm_num
  have h := Real.rpow_le_rpow hJ hCS (by norm_num : 0 ≤ (2/3:ℝ))
  rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),he,mul_comm] at h
  exact h

theorem heatMajorant_scalar_growth {p : ℝ} (hp : 2 ≤ p) :
    let l := Real.log (p-1)/2
    0 ≤ l ∧ Real.sqrt (1+l) * Real.exp ((3/2)*l) ≤ 2*p^(7/8 : ℝ) := by
  let l := Real.log (p-1)/2
  have h₁ : 0 < p-1 := by linarith
  have hl : 0 ≤ l := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hS : Real.sqrt (1+l) ≤ 2*Real.exp (l/4) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),mul_pow,← Real.exp_natCast_mul]
    have he : (2 : ℕ) * (l/4) = l/2 := by push_cast; ring
    rw [he]
    have hb := Real.add_one_le_exp (l/2)
    nlinarith only [hl,hb]
  have hPow : Real.exp ((7/4)*l) = (p-1)^(7/8 : ℝ) := by
    rw [Real.rpow_def_of_pos h₁]
    congr 1
    unfold l
    ring
  exact ⟨hl,calc
      _ ≤ (2*Real.exp (l/4))*Real.exp ((3/2)*l) :=
        mul_le_mul_of_nonneg_right hS (Real.exp_pos _).le
      _ = 2*(p-1)^(7/8 : ℝ) := by
        rw [mul_assoc,← Real.exp_add,show l/4+(3/2)*l=(7/4)*l by ring,hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h₁.le (sub_le_self p zero_le_one) (by norm_num)) (by norm_num)⟩

theorem heatMajorant_compare (hn : 0 < n) (hPair : SmoothPair ρ A) {w : Amb n → ℝ}
    (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ x, 0 ≤ w x)
    (hGen : ∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y)
    {l : ℝ} (hl : 0 ≤ l) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    weightedHeatDensity (kernel n) (weighted ρ) w 1 x ≤
      Real.sqrt (1+l) * Real.exp ((3/2)*l) *
        heatApply (kernel n) l (weightedHeatDensity (kernel n) (weighted ρ) w 1) x := by
  let h := hPair.2.2.1
  letI : IsProbabilityMeasure (weighted ρ) := h.1
  have he : heatApply (kernel n) l (weightedHeatDensity (kernel n) (weighted ρ) w 1) x =
      weightedHeatDensity (kernel n) (weighted ρ) w (1+l) x := by
    rcases hl.eq_or_lt with h₀|hpos
    · subst l
      simp [heatApply]
    · rw [weightedHeatDensity_semigroup hn h.2.1 zero_lt_one hpos hw.continuous hx,add_comm l]
  rw [he]
  have hM := weighted_actual_heat_density_monotone hn hPair hw hw₀ hGen hx
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) (mem_Ioi.mpr (by positivity : 0 < 1+l)) (by linarith)
  change Real.sqrt 1 * Real.exp ((3/2)*1) * weightedHeatDensity (kernel n) (weighted ρ) w 1 x ≤
    Real.sqrt (1+l) * Real.exp ((3/2)*(1+l)) * weightedHeatDensity (kernel n) (weighted ρ) w (1+l) x at hM
  simp only [Real.sqrt_one,one_mul,mul_one] at hM
  rw [show (3/2 : ℝ)*(1+l) = (3/2)+(3/2)*l by ring,Real.exp_add] at hM
  apply le_of_mul_le_mul_left _ (Real.exp_pos (3/2))
  convert hM using 1 <;> ring

theorem weightedHeatDensity_nonneg_on_sphere (hn : 0 < n)
    {σ : Measure (Amb n)} (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n)
    {w : Amb n → ℝ} (hw₀ : ∀ y, 0 ≤ w y)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ weightedHeatDensity (kernel n) σ w t x := by
  apply integral_nonneg_of_ae
  exact hσ.mono fun y hy => mul_nonneg (kernel_positive hn ht hx hy).le (hw₀ y)

/-- All time-one heat majorant moments, with a single absolute constant.
The exponent retains the original one-eighth gain. -/
theorem heatMajorant_p_norm :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
      SmoothPair ρ A → ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w → (∀ y, 0 ≤ w y) →
      (∀ y, ‖y‖ = Real.sqrt n → Lop A w y ≤ (3/2)*w y) →
      (∫ y, w y ∂weighted ρ) ≤ 25/9 → ∀ p ≥ 2,
      heatRealPNorm n p (weightedHeatDensity (kernel n) (weighted ρ) w 1) ≤ C*p^(7/8 : ℝ) := by
  let B := Real.sqrt 2 * Real.exp (3/2)
  have hB : 0 ≤ B := by positivity
  refine ⟨2*(B^3*(25/9)),by positivity,?_⟩
  intro n hn ρ A hPair w hw hw₀ hGen hMass p hp
  have hn₀ : 0 < n := by omega
  let h := hPair.2.2.1
  letI : IsProbabilityMeasure (weighted ρ) := h.1
  let W := weightedHeatDensity (kernel n) (weighted ρ) w 1
  have hW : ContDiff ℝ ∞ W := weightedHeatDensity_smooth hn₀ h.2.1 zero_lt_one hw
  have hWpos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ W x :=
    weightedHeatDensity_nonneg_on_sphere hn₀ h.2.1 hw₀ zero_lt_one hx
  let U (r : ℝ) := heatApply (kernel n) r W
  let b := ∫ x, W x ∂round n
  let a := heatRealPNorm n 2 W
  have hapos := heatRealPNorm_nonneg 2 W
  have hb : 0 ≤ b := integral_nonneg_of_ae ((round_support n).mono fun x hx => hWpos x hx)
  have hb₁ : b ≤ 25/9 := (weightedHeatDensity_mass hn₀ h.2.1 zero_lt_one hw.continuous).trans_le hMass
  have hU (r : ℝ) (hr : 0 ≤ r) : ContDiff ℝ ∞ (U r) :=
    round_heat_slices_contDiff (actual_heat_kernel hn₀) hW hr
  have hComp (r : ℝ) (hr : 0 ≤ r) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      W x ≤ (Real.sqrt (1+r)*Real.exp ((3/2)*r)) * U r x :=
    heatMajorant_compare hn₀ hPair hw hw₀ hGen hr hx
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
