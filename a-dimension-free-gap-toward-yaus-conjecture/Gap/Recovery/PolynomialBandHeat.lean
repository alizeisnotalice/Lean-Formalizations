module

public import Gap.Moving.BoundedHeatExit
public import Gap.Endpoint.CommonHeatBandBootstrap

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Moving Heat Geometry
open scoped Topology

variable {n : ℕ}

theorem dyadic_gaussian_sum_fifth {r : ℝ} (hr : 16 ≤ r) (N : ℕ) :
    (∑ k ∈ Finset.range N, (32 : ℝ)^(k+1)*(2*Real.exp (-(r*(49/32 : ℝ)^k)))) ≤ 128*Real.exp (-r) := by
  have hr₀ : 0 ≤ r := (by norm_num : (0 : ℝ) ≤ 16).trans hr
  have hp (k : ℕ) : (32 : ℝ)^(k+1)*(2*Real.exp (-(r*(49/32 : ℝ)^k))) ≤
      (64*Real.exp (-r))*(1/2 : ℝ)^k := by
    have hb : 1+(k:ℝ)*(17/32) ≤ (49/32 : ℝ)^k := by
      simpa only [show (1 : ℝ)+17/32 = 49/32 by norm_num] using
        (one_add_mul_le_pow (show (-2 : ℝ) ≤ 17/32 by norm_num) k)
    have hmul := mul_le_mul_of_nonneg_left hb hr₀
    have hc : 8 ≤ r*(17/32) := by linarith only [hr]
    have hk := mul_le_mul_of_nonneg_left hc (show 0 ≤ (k:ℝ) by positivity)
    have hd : -(r*(49/32 : ℝ)^k) ≤ -r+(-8)*(k:ℝ) := by nlinarith only [hmul,hk]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hd) (show 0 ≤ (2 : ℝ) by norm_num)) (by positivity)).trans
    rw [Real.exp_add,mul_comm (-8 : ℝ) (k:ℝ),Real.exp_natCast_mul,pow_succ]
    have hExp : Real.exp (-8) ≤ 1/64 := by
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1/64)]
      have hOne : 2 ≤ Real.exp 1 := by have h := Real.add_one_le_exp (1:ℝ); linarith only [h]
      calc
        _ ≤ (2:ℝ)^8 := by norm_num
        _ ≤ (Real.exp 1)^8 := pow_le_pow_left₀ (by norm_num) hOne _
        _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
    have hg := pow_le_pow_left₀ (Real.exp_nonneg _) hExp k
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _)) (by norm_num : (0 : ℝ) ≤ 2))
      (show 0 ≤ (32 : ℝ)^k*32 by positivity)).trans_eq ?_
    rw [show (32 : ℝ)^k * 32 * (2 * (Real.exp (-r) * (1/64 : ℝ)^k)) =
      (64*Real.exp (-r)) * ((32 : ℝ)^k*(1/64 : ℝ)^k) by ring,← mul_pow]
    congr 2
    norm_num
  have hG (N : ℕ) : (∑ k ∈ Finset.range N, (1/2 : ℝ)^k) = 2*(1-(1/2 : ℝ)^N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih,pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range N, (64*Real.exp (-r))*(1/2 : ℝ)^k := Finset.sum_le_sum fun k _ => hp k
    _ = 64*Real.exp (-r)*(2*(1-(1/2 : ℝ)^N)) := by rw [← Finset.mul_sum,hG]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (sub_le_self (1 : ℝ) (show 0 ≤ (1/2 : ℝ)^N by positivity))
        (show 0 ≤ 128*Real.exp (-r) by positivity)
      linarith only [h]

/-- First-exit Gaussian domination for the actual scalar heat kernel. The
hypotheses describe the one-step displacement law, the remaining-time
supremum, and the vanishing terminal contribution separately. -/
theorem dyadic_heat_gaussian_exit_fifth {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A : ℝ} (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hΛ : 16 ≤ B^2*t/(2048*D*s))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ k y, ‖y‖ = Real.sqrt n → measureHeat σ (dyadicHeatTime s k) y ≤ A*(32 : ℝ)^k)
    {R : ℕ → ℝ} (hR : ∀ k, 0 ≤ R k) (hRlim : Tendsto R atTop (𝓝 0))
    (hEnd : ∀ k y, ‖y‖ = Real.sqrt n → C+dyadicLevelBuffer B k ≤ g y →
      measureHeat σ (dyadicHeatTime s k) y ≤ R k)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 128*A*Real.exp (-(B^2*t/(2048*D*s))) := by
  let Λ := B^2*t/(2048*D*s)
  let d := dyadicHeatTime s
  let h := fun k => d (k+1)
  let b := fun k => C+dyadicLevelBuffer B k
  let M := fun k => A*(32 : ℝ)^k
  let P := fun k => 2*Real.exp (-(Λ*(49/32 : ℝ)^k))
  have hd (k : ℕ) : 0 < d k := dyadicHeatTime_positive hs k
  have hh (k : ℕ) : 0 < h k := hd (k+1)
  have hU (k : ℕ) : h k ≤ t := by
    have he : 1 ≤ (2 : ℝ)^(k+1) := one_le_pow₀ (by norm_num)
    exact (div_le_self hs.le he).trans hst
  have hBd (k : ℕ) : b k-b (k+1) = dyadicLevelBuffer B k-dyadicLevelBuffer B (k+1) := by
    dsimp [b]
    ring
  have hTail' (k : ℕ) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      (∫ z in {z | b k-b (k+1) < |g z-g y|}, kernel n (h k) y z ∂round n) ≤ P k := by
    rw [hBd]
    have h := hTail y hy (h k) ⟨hh k,hU k⟩ _ (dyadicLevelBuffer_drift hD.le hs hst hB k)
    rw [dyadicLevelBuffer_exponent hD hs k] at h
    exact h
  have hX : b 0 ≤ g x := by simpa [b,dyadicLevelBuffer] using hxB
  have hAll (N : ℕ) : measureHeat σ s x ≤ 128*A*Real.exp (-Λ)+R N := by
    have hF' := measureHeat_first_exit_finite hn hσ hg (hR N) hd hh
      (dyadicHeatTime_split s) (M := M) (P := P) (b := b)
      (fun k => mul_nonneg hA (by positivity)) (fun k => by dsimp [P]; positivity)
      hF hTail' (hEnd N) x hx hX
    have hd₀ : d 0 = s := by simp [d,dyadicHeatTime]
    rw [hd₀] at hF'
    apply hF'.trans
    have heq : (∑ k ∈ Finset.range N, M (k+1)*P k) =
        A*(∑ k ∈ Finset.range N, (32 : ℝ)^(k+1)*(2*Real.exp (-(Λ*(49/32 : ℝ)^k)))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by dsimp [M,P]; ring
    rw [heq]
    have hsum := mul_le_mul_of_nonneg_left (dyadic_gaussian_sum_fifth hΛ N) hA
    exact add_le_add (hsum.trans_eq (by ring)) le_rfl
  have hlim := tendsto_const_nhds (x := 128*A*Real.exp (-Λ)) |>.add hRlim
  simpa only [add_zero] using le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hAll

/-- The density left at a fixed positive distance from the support goes to
zero after any number of bisections. A fixed-input density bound suffices
for this terminal error and does not enter the Gaussian prefactor. -/
theorem measureHeat_restricted_gaussian_exit_fifth (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A L : ℝ} (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΛ : 16 ≤ B^2*t/(2048*D*s))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ k y, ‖y‖ = Real.sqrt n → measureHeat σ (dyadicHeatTime s k) y ≤ A*(32 : ℝ)^k)
    (hσL : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ C})
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 128*A*Real.exp (-(B^2*t/(2048*D*s))) := by
  have ht := hs.trans_le hst
  have hBp : 0 < B := (show 0 < (16:ℝ)*D by positivity).trans_le hB
  let γ := B^2*t/(256*D*s)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let R := fun k : ℕ => 2*L*Real.exp (-γ*(2:ℝ)^k)
  have hRp (k : ℕ) : 0 ≤ R k := by dsimp [R]; positivity
  have hRlim : Tendsto R atTop (𝓝 0) := by
    have hPow := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    have hArg := (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)).2 hPow
    have hExp := Real.tendsto_exp_atBot.comp hArg
    simpa only [Function.comp_apply,mul_zero] using hExp.const_mul (2*L)
  refine dyadic_heat_gaussian_exit_fifth hn hσ hg hD hB hs hst hA hΛ hTail hF hRp hRlim ?_ hx hxB
  intro k y hy hyb
  let d := dyadicHeatTime s k
  have hd := dyadicHeatTime_positive hs k
  have hdt : d ≤ t := (div_le_self hs.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hst
  let Z := {z | g z ≤ C}
  let E := {z | B/4 < |g z-g y|}
  have hZE : Z ⊆ E := by
    intro z hz
    have hz' : g z ≤ C := hz
    have hyb' : C+B/2+(B/2)*(7/8 : ℝ)^k ≤ g y := by simpa only [dyadicLevelBuffer,add_assoc] using hyb
    have hbuf : 0 ≤ B/2*(7/8 : ℝ)^k := by positivity
    have hAbs := neg_le_abs (g z-g y)
    change B/4 < |g z-g y|
    linarith only [hyb',hz',hbuf,hAbs,hBp]
  have hσE : σ ≤ ENNReal.ofReal L • (round n).restrict E := by
    apply hσL.trans
    gcongr
  have hI : Integrable (kernel n d y) (round n) := (isotropic_round_stress hn).integrable
    (kernel_slice hn hd y).continuous
  have hK : 0 ≤ᵐ[(round n).restrict E] kernel n d y :=
    ae_restrict_of_ae ((round_support n).mono fun z hz => (kernel_positive hn hd hy hz).le)
  have hJ := integral_mono_measure hσE (Measure.ae_smul_measure hK _) (hI.restrict.smul_measure ENNReal.ofReal_lt_top.ne)
  change measureHeat σ d y ≤ _ at hJ
  rw [integral_smul_measure,ENNReal.toReal_ofReal hL,smul_eq_mul] at hJ
  have hB' : 2*(D/t)*d ≤ B/4 := by
    have hh := mul_le_mul_of_nonneg_left hdt (show 0 ≤ 2*(D/t) by positivity)
    have he : 2*(D/t)*t = 2*D := by field_simp [ht.ne']
    rw [he] at hh
    linarith only [hh,hB,hD]
  have hG := hTail y hy d ⟨hd,hdt⟩ (B/4) hB'
  have he : -((B/4)^2*t/(16*D*d)) = -γ*(2:ℝ)^k := by
    dsimp [d,dyadicHeatTime,γ]
    field_simp [hD.ne',hs.ne']
    <;> ring
  rw [he] at hG
  exact hJ.trans ((mul_le_mul_of_nonneg_left hG hL).trans_eq (by dsimp [R]; ring))

/-- The normalized first-exit estimate for scalar growth exponents at most
one, used at the smaller common exponent. -/
theorem measureHeat_normalized_exit_polynomial {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D B s t C A L β : ℝ} (hb₁ : β ≤ 5) (hD : 0 < D) (hB : 16*D ≤ B) (hs : 0 < s) (hst : s ≤ t)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hΛ : 16 ≤ B^2/(2048*D))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hF : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ A*(t/l)^β)
    (hσL : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ C})
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (hxB : C+B ≤ g x) :
    measureHeat σ s x ≤ 128*A*(t/s)^β*Real.exp (-(B^2*t/(2048*D*s))) := by
  let P := (t/s)^β
  have ht := hs.trans_le hst
  have hP : 0 ≤ P := Real.rpow_nonneg (div_nonneg ht.le hs.le) _
  have hΛ' : 16 ≤ B^2*t/(2048*D*s) := by
    have he : B^2*t/(2048*D*s) = (B^2/(2048*D))*(t/s) := by ring
    rw [he]
    exact hΛ.trans (le_mul_of_one_le_right (by positivity) ((one_le_div hs).mpr hst))
  have hF' (k : ℕ) (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      measureHeat σ (dyadicHeatTime s k) y ≤ (A*P)*(32 : ℝ)^k := by
    have hp : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hd : dyadicHeatTime s k ∈ Ioc 0 t :=
      ⟨dyadicHeatTime_positive hs k,(div_le_self hs.le hp).trans hst⟩
    have he : t/dyadicHeatTime s k = (t/s)*2^k := by
      rw [dyadicHeatTime,div_div_eq_mul_div]
      ring
    have hb := hF _ hd y hy
    rw [he,Real.mul_rpow (div_nonneg ht.le hs.le) (by positivity)] at hb
    have hpow : ((2 : ℝ)^k)^β ≤ (32 : ℝ)^k := by
      calc
        _ ≤ ((2 : ℝ)^k)^(5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp hb₁
        _ = _ := by
          rw [show (5:ℝ) = ((5:ℕ):ℝ) from rfl,Real.rpow_natCast,← pow_mul,mul_comm k, pow_mul]
          norm_num
    exact hb.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg hA hP))
  have he := measureHeat_restricted_gaussian_exit_fifth hn hσ hg hD hB hs hst (mul_nonneg hA hP) hL hΛ'
    hTail hF' hσL hx hxB
  exact he.trans_eq (by dsimp [P]; ring)

/-- Bootstrap the in-band upper bound uniformly over all outputs. -/
theorem measureHeat_band_bootstrap_polynomial {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D R t Clo Chi A L β : ℝ} (hb₀ : 0 ≤ β) (hb₁ : β ≤ 5) (hD : 0 < D) (hR : 16*D ≤ R) (ht : 0 < t) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hΛ : 16 ≤ R^2/(2048*D)) (hAbsorb : 128*Real.exp (-(R^2/(2048*D))) ≤ 1/2)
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
      have h := measureHeat_normalized_exit_polynomial hn hσ hk hb₁ hD hR hl.1 hl.2 hL' hL hΛ
        hTailK hF hσC hy hyC
      have hpow : R^2/(2048*D) ≤ R^2*t/(2048*D*l) := by
        have he : R^2*t/(2048*D*l) = (R^2/(2048*D))*(t/l) := by ring
        rw [he]
        exact le_mul_of_one_le_right (by positivity) ((one_le_div hl.1).mpr hl.2)
      have he : 128*Real.exp (-(R^2*t/(2048*D*l))) ≤ 1/2 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (by norm_num)).trans hAbsorb
      calc
        _ ≤ (L'*(t/l)^β)*(128*Real.exp (-(R^2*t/(2048*D*l)))) := h.trans_eq (by ring)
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
theorem measureHeat_band_gaussian_polynomial {n : ℕ} (hn : 0 < n) {σ : Measure (Amb n)} [IsFiniteMeasure σ]
    (hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n) {g : Amb n → ℝ} (hg : Measurable g)
    {D R t Clo Chi A L β : ℝ} (hb₁ : β ≤ 5) (hD : 0 < D) (hR : 16*D ≤ R) (ht : 0 < t) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hΛ : 16 ≤ R^2/(2048*D))
    (hTail : ∀ y, ‖y‖ = Real.sqrt n → ∀ h ∈ Ioc 0 t, ∀ b, 2*(D/t)*h ≤ b →
      (∫ z in {z | b < |g z-g y|}, kernel n h y z ∂round n) ≤
        2*Real.exp (-(b^2*t/(16*D*h))))
    (hBound : ∀ l ∈ Ioc 0 t, ∀ y, ‖y‖ = Real.sqrt n → measureHeat σ l y ≤ A*(t/l)^β)
    (hσHi : σ ≤ ENNReal.ofReal L • (round n).restrict {y | g y ≤ Chi})
    (hσLo : σ ≤ ENNReal.ofReal L • (round n).restrict {y | -g y ≤ -Clo})
    {l : ℝ} (hl : l ∈ Ioc 0 t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    measureHeat σ l x ≤ (128*Real.exp (R^2/(2048*D)))*A*(t/l)^β*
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
      _ ≤ (A*(t/l)^β)*(128*(Real.exp (R^2/(2048*D)) * Real.exp (-(B^2/(2048*D))))) :=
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
        measureHeat σ l x ≤ 128*A*(t/l)^β*Real.exp (-(B^2*t/(2048*D*l))) :=
      measureHeat_normalized_exit_polynomial hn hσ hk hb₁ hD hB hl.1 hl.2 hA hL hBΛ hTailK hBound hσC hx hyC
    have hExit' : measureHeat σ l x ≤ 128*A*(t/l)^β*Real.exp (-(B^2*t/(2048*D*l))) := by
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
      _ ≤ 128*A*(t/l)^β*Real.exp (-(B^2/(2048*D))) :=
        hExit'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (by positivity))
      _ ≤ _ := by
        have he := le_mul_of_one_le_left (show 0 ≤ 128*A*(t/l)^β*Real.exp (-(B^2/(2048*D))) by positivity) hprep
        exact he.trans_eq (by ring)

end YauGap.Recovery
