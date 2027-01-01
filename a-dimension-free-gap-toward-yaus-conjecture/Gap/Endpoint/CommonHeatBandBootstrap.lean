module

public import Gap.Moving.HeatBandBootstrap

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Heat
open scoped Topology ENNReal

/-- The normalized first-exit estimate for scalar growth exponents at most
one, used at the smaller common exponent. -/
theorem measureHeat_normalized_exit_exponent {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A L β : ℝ} (hb₁ : β ≤ 1) (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΛ : 8 ≤ B^2/(2048*D))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ A*(t/l)^β)
    (hσL : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ C})
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 8*A*(t/s)^β*Real.exp (-(B^2*t/(2048*D*s))) := by
  let P := (t/s)^β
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
    have hpow : ((2 : ℝ)^k)^β ≤ (2 : ℝ)^k := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp hb₁
    exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hP))
  have he := measureHeat_restricted_gaussian_exit hn hσ hg hD hB hs hst (mul_nonneg hA hP) hL hΛ'
    hTail hF' hσL hx hxB
  exact he.trans_eq (by dsimp [P]; ring)

/-- Bootstrap the in-band upper bound uniformly over all outputs. -/
theorem measureHeat_band_bootstrap_exponent {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D R t Clo Chi A L β : ℝ} (hb₀ : 0 ≤ β) (hb₁ : β ≤ 1) (hD : 0 < D) (hR : 16*D ≤ R) (ht : 0 < t) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hΛ : 8 ≤ R^2/(2048*D)) (hAbsorb : 8*Real.exp (-(R^2/(2048*D))) ≤ 1/2)
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hNear : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → Clo-R ≤ g y → g y ≤ Chi+R →
      measureHeat σ l y ≤ A*(t/l)^β)
    (hInit : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ L)
    (hσHi : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi})
    (hσLo : σ ≤ ENNReal.ofReal L • (round n).restrict {y | -g y ≤ -Clo}) :
    ∀ l ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt n → measureHeat σ l x ≤ (2*A)*(t/l)^β := by
  let F := fun L' : ℝ => ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n →
    measureHeat σ l y ≤ L'*(t/l)^β
  have hStep (L' : ℝ) (hL' : 0 ≤ L') (hF : F L') : F (A+L'/2) := by
    intro l hl y hy
    have hz : 0 ≤ (t/l)^β := Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _
    have hGauss (k : Amb n → ℝ) (hk : Measurable k) (C : ℝ) (hyC : C+R ≤ k y)
        (hσC : σ ≤ ENNReal.ofReal L • (round n).restrict {z | k z ≤ C})
        (hTailK : ∀ x, ‖x‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
          (∫ z in {z | b < |k z-k x|}, kernel n h x z ∂round n) ≤
            2*Real.exp (-(b^2*t/(16*D*h)))) : measureHeat σ l y ≤ (L'/2)*(t/l)^β := by
      have h := measureHeat_normalized_exit_exponent hn hσ hk hb₁ hD hR hl.1 hl.2 hL' hL hΛ
        hTailK hF hσC hy hyC
      have hpow : R^2/(2048*D) ≤ R^2*t/(2048*D*l) := by
        have he : R^2*t/(2048*D*l) = (R^2/(2048*D))*(t/l) := by ring
        rw [he]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hl.1).mpr hl.2)
      have he : 8*Real.exp (-(R^2*t/(2048*D*l))) ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (by norm_num)).trans hAbsorb
      calc
        _ ≤ (L'*(t/l)^β)*(8*Real.exp (-(R^2*t/(2048*D*l)))) := h.trans_eq (by ring)
        _ ≤ (L'*(t/l)^β)*(1/2) := mul_le_mul_of_nonneg_left he (mul_nonneg hL' hz)
        _ = _ := by ring
    by_cases hLower : Clo-R ≤ g y
    · by_cases hUpper : g y ≤ Chi+R
      · exact (hNear l hl y hy hLower hUpper).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hz)
      · exact (hGauss g hg Chi (le_of_not_ge hUpper) hσHi hTail).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hz)
    · have hLy : -Clo+R ≤ -g y := by linarith only [lt_of_not_ge hLower]
      have h' := hGauss (fun y => -g y) hg.neg (-Clo) hLy hσLo (fun y hy h hh b hb => by
        have e : {z | b < |-g z-(-g y)|} = {z | b < |g z-g y|} := by
          ext z
          change (_ < |-_ - (-_)|) ↔ (_ < |_ - _|)
          rw [show -g z-(-g y) = -(g z-g y) by ring,abs_neg]
        rw [e]
        exact hTail y hy h hh b hb)
      exact h'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hz)
  have hF (k : ℕ) : F (2*A+L*(1/2 : ℝ)^k) := by
    induction k with
    | zero =>
      intro l hl y hy
      have hp : 1 ≤ (t/l)^β := Real.one_le_rpow ((one_le_div hl.1).mpr hl.2) hb₀
      have he : L ≤ 2*A+L*(1/2 : ℝ)^0 := by simp; linarith only [hA]
      exact (hInit l hl y hy).trans ((le_mul_of_one_le_right hL hp).trans
        (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _)))
    | succ k ih =>
      have hp : 0 ≤ 2*A+L*(1/2 : ℝ)^k := by positivity
      have hn := hStep _ hp ih
      have he : 2*A+L*(1/2 : ℝ)^(k+1) = A+(2*A+L*(1/2 : ℝ)^k)/2 := by rw [pow_succ]; ring
      simpa only [he] using hn
  intro l hl x hx
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  have hlim' : Tendsto (fun k : ℕ => (2*A+L*(1/2 : ℝ)^k)*(t/l)^β) atTop
      (𝓝 ((2*A)*(t/l)^β)) := by
    have hh := (tendsto_const_nhds (x := 2*A)).add (hlim.const_mul L)
    simpa only [mul_zero,add_zero] using hh.mul_const ((t/l)^β)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim' (fun k => hF k l hl x hx)

/-- Gaussian decay away from the band, preserving the short-time exponent. -/
theorem measureHeat_band_gaussian_exponent {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D R t Clo Chi A L β : ℝ} (hb₁ : β ≤ 1) (hD : 0 < D) (hR : 16*D ≤ R) (ht : 0 < t) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hΛ : 8 ≤ R^2/(2048*D))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hBound : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ A*(t/l)^β)
    (hσHi : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi})
    (hσLo : σ ≤ ENNReal.ofReal L • (round n).restrict {y | -g y ≤ -Clo})
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    measureHeat σ l x ≤ (8*Real.exp (R^2/(2048*D)))*A*(t/l)^β*
      Real.exp (-((logBandDistance Clo Chi (g x))^2/(2048*D))) := by
  let B := logBandDistance Clo Chi (g x)
  have hRp : 0 < R := (show 0 < (16:ℝ)*D by positivity).trans_le hR
  have hBp : 0 ≤ B := le_max_left _ _
  have hD' : 0 < 2048*D := by positivity
  have hprep : 1 ≤ Real.exp (R^2/(2048*D)) := Real.one_le_exp (by positivity)
  have hP : 0 ≤ (t/l)^β := Real.rpow_nonneg (div_nonneg ht.le hl.1.le) _
  by_cases hBR : B ≤ R
  · have hD₀ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hBp hBR 2) hD'.le
    have he : 1 ≤ Real.exp (R^2/(2048*D))*Real.exp (-(B^2/(2048*D))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith only [hD₀])
    refine (hBound l hl x hx).trans ?_
    calc
      _ ≤ (A*(t/l)^β)*(8*(Real.exp (R^2/(2048*D)) * Real.exp (-(B^2/(2048*D))))) :=
        le_mul_of_one_le_right (mul_nonneg hA hP) (by linarith only [he])
      _ = _ := by ring
  · have hRB : R ≤ B := le_of_not_ge hBR
    have hB := hR.trans hRB
    have hB₀ : 0 < B := hRp.trans_le hRB
    have hBΛ := hΛ.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hRp.le hRB 2) hD'.le)
    have hExit (k : Amb n → ℝ) (hk : Measurable k) (C : ℝ) (hyC : C+B ≤ k x)
        (hσC : σ ≤ ENNReal.ofReal L • (round n).restrict {z | k z ≤ C})
        (hTailK : ∀ x, ‖x‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
          (∫ z in {z | b < |k z-k x|}, kernel n h x z ∂round n) ≤
            2*Real.exp (-(b^2*t/(16*D*h)))) :
        measureHeat σ l x ≤ 8*A*(t/l)^β*Real.exp (-(B^2*t/(2048*D*l))) :=
      measureHeat_normalized_exit_exponent hn hσ hk hb₁ hD hB hl.1 hl.2 hA hL hBΛ hTailK hBound hσC hx hyC
    have hExit' : measureHeat σ l x ≤ 8*A*(t/l)^β*Real.exp (-(B^2*t/(2048*D*l))) := by
      have hBmax : B = max (Clo-g x) (g x-Chi) := by
        by_contra he
        have hLess := lt_of_not_ge (fun he' => he (max_eq_right he'))
        have hz : B = 0 := max_eq_left hLess.le
        exact hB₀.ne' hz
      rcases le_total (Clo-g x) (g x-Chi) with he | he
      · apply hExit g hg Chi _ hσHi hTail
        rw [hBmax,max_eq_right he]
        linarith
      · refine hExit (fun y => -g y) hg.neg (-Clo) ?_ hσLo ?_
        · rw [hBmax,max_eq_left he]
          ring_nf
          exact le_rfl
        · intro y hy h hh b hb
          have e : {z | b < |-g z-(-g y)|} = {z | b < |g z-g y|} := by
            ext z
            change (_ < |-_ - (-_)|) ↔ (_ < |_ - _|)
            rw [show -g z-(-g y) = -(g z-g y) by ring,abs_neg]
          rw [e]
          exact hTail y hy h hh b hb
    have hpow : B^2/(2048*D) ≤ B^2*t/(2048*D*l) := by
      rw [show B^2*t/(2048*D*l) = (B^2/(2048*D))*(t/l) by ring]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hl.1).mpr hl.2)
    calc
      _ ≤ 8*A*(t/l)^β*Real.exp (-(B^2/(2048*D))) :=
        hExit'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (by positivity))
      _ ≤ _ := by
        have he := le_mul_of_one_le_left (show 0 ≤ 8*A*(t/l)^β*Real.exp (-(B^2/(2048*D))) by positivity) hprep
        exact he.trans_eq (by ring)

end YauGap.Endpoint
