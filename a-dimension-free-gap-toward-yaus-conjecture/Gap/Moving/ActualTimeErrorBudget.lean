module

public import Gap.Moving.ActualTimeErrorBand

@[expose] public noncomputable section

open MeasureTheory Filter Set TensorProduct InnerProductSpace Function
open scoped ENNReal TensorProduct InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry YauGap.Selection

set_option maxHeartbeats 1300000 in
/-- The time-identity error in (W:18a), with the law of the actual sampled
normal. The two nonendpoint terms retain their small powers of outer time. -/
theorem actual_time_error_budget {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ ε^2/32) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hSmall : C₀*(2^196 : ℝ)*T^36 ≤ 1)
    {ι : Type*} [Fintype ι]
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫_ℝ = 0) :
    let τ := weighted ρ
    let U := ε^2/32
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := auxiliaryCorrectionCoeff ε
    let D := (24*C₀*Real.exp 1935000)*(M^2*K)*s
    let C₇ := ENNReal.ofReal (3*(C₀*s)*96^2*48*(D*(1+C*U^4)/96))
    let C₃ := ENNReal.ofReal (3*(C₀*s)*96^2*10*(D*C/92))
    let Cₑ := ENNReal.ofReal (3*(C₀*s))*ENNReal.ofReal ((96/94 : ℝ)*bandLogTimeConstant c₀ C₀*s)*
      ENNReal.ofReal (144*M^2*K)
    (∫⁻ w in Iic (Real.log T), (∫⁻ x, averageTimeIdentityError τ A W v r ν (Real.exp w)
      (cutoffTime (Real.exp w)) x ∂σ (Real.exp w))) ≤
      C₇*ENNReal.ofReal (T^7/7)+C₃*ENNReal.ofReal (T^3/3)+Cₑ := by
  let τ := weighted ρ
  let U := ε^2/32
  let W := obstacleWeight b (weightedH2Value p u)
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let σ := fun t => (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
  let E := obstacleRelativeEnergy b p A u
  let E₀ := τ.withDensity fun y => ENNReal.ofReal (E y)
  let C := auxiliaryCorrectionCoeff ε
  let D := (24*C₀*Real.exp 1935000)*(M^2*K)*s
  let C₇ := ENNReal.ofReal (3*(C₀*s)*96^2*48*(D*(1+C*U^4)/96))
  let C₃ := ENNReal.ofReal (3*(C₀*s)*96^2*10*(D*C/92))
  let D₀ := ENNReal.ofReal (3*(C₀*s))
  let Cₑ := D₀*ENNReal.ofReal ((96/94 : ℝ)*bandLogTimeConstant c₀ C₀*s)*ENNReal.ofReal (144*M^2*K)
  let I := Iic (Real.log T)
  let P := fun t => ∫⁻ x, (∫⁻ l in Ioi t, ENNReal.ofReal (movingHeatTimeDensity t l*l)*
    (∫⁻ y, positiveKernel n (l,x,y) ∂E₀)) ∂σ t
  let f₇ := fun w => C₇*ENNReal.ofReal ((Real.exp w)^7)
  let f₃ := fun w => C₃*ENNReal.ofReal ((Real.exp w)^3)
  let fₑ := fun w => D₀*P (Real.exp w)
  change (∫⁻ w in I, (∫⁻ x, averageTimeIdentityError τ A W v r ν (Real.exp w)
    (cutoffTime (Real.exp w)) x ∂σ (Real.exp w))) ≤
    C₇*ENNReal.ofReal (T^7/7)+C₃*ENNReal.ofReal (T^3/3)+Cₑ
  have hC₀ := hc.trans_le hcc
  have hPoint : ∀ᵐ w ∂volume.restrict I,
      (∫⁻ x, averageTimeIdentityError τ A W v r ν (Real.exp w)
        (cutoffTime (Real.exp w)) x ∂σ (Real.exp w)) ≤ f₇ w+f₃ w+fₑ w := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Iic] with w hw
    let t := Real.exp w
    have ht : 0 < t := Real.exp_pos _
    have htT : t ≤ T := (Real.le_log_iff_exp_le hT).mp hw
    have htU : 2*t ≤ U := by change 2*T ≤ U at hTU; linarith only [htT,hTU]
    have hCut' : 4*cutoffTime t ≤ U := by
      have h := Real.rpow_le_rpow ht.le htT (by norm_num : 0 ≤ (11/12:ℝ))
      change cutoffTime t ≤ cutoffTime T at h
      change 4*cutoffTime T ≤ U at hCut
      linarith only [h,hCut]
    have hsmall' : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 48) (by positivity)).trans hsmall
    have htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1 := by
      have he : 1 ≤ Real.exp 1920000 := Real.one_le_exp (by norm_num)
      refine le_trans ?_ hsmall'
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC₀.le)
        (show 0 ≤ (2^52 : ℝ)*t^48 by positivity)
      nlinarith only [h]
    have hSmall' : C₀*(2^196 : ℝ)*t^36 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htT 36) (by positivity)).trans hSmall
    exact actual_time_error_band hn p pair hs hε hb hM u q hq hqK hq₀ hu hE
      hc hcc ht (htT.trans hT₁) htU hCut' hsmall' htSmall hSmall' r ν hr hν
  have hM₇ : Measurable f₇ := by
    unfold f₇
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const 7))
  have hM₃ : Measurable f₃ := by
    unfold f₃
    exact measurable_const.mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const 3))
  have hM₀ : Measurable (fun w => f₇ w+f₃ w) := hM₇.add hM₃
  refine (lintegral_mono_ae hPoint).trans ?_
  rw [lintegral_add_left hM₀,lintegral_add_left hM₇]
  have hTail (k : ℕ) (hk : 0 < k) :
      (∫⁻ w in I, ENNReal.ofReal ((Real.exp w)^k)) = ENNReal.ofReal (T^k/k) := by
    have h := log_time_power_lintegral (a := (k:ℝ)) (by exact_mod_cast hk) hT
    simpa only [Real.rpow_natCast] using h
  have hInt₇ : (∫⁻ w in I, f₇ w) = C₇*ENNReal.ofReal (T^7/7) := by
    unfold f₇
    have hm : Measurable (fun w => ENNReal.ofReal ((Real.exp w)^7)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const 7)
    rw [lintegral_const_mul _ hm]
    exact congrArg (C₇ * ·) (hTail 7 (by norm_num))
  have hInt₃ : (∫⁻ w in I, f₃ w) = C₃*ENNReal.ofReal (T^3/3) := by
    unfold f₃
    have hm : Measurable (fun w => ENNReal.ofReal ((Real.exp w)^3)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.pow_const 3)
    rw [lintegral_const_mul _ hm]
    exact congrArg (C₃ * ·) (hTail 3 (by norm_num))
  rw [hInt₇,hInt₃]
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hEi := obstacleRelativeEnergy_integrable p pair u b M huM
  have hEpos := obstacleRelativeEnergy_nonneg p pair u b
  have hMass : E₀ univ = ENNReal.ofReal (∫ y, E y ∂τ) := by
    dsimp only [E₀]
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← ofReal_integral_eq_lintegral_ofReal hEi hEpos]
  let : IsFiniteMeasure E₀ := ⟨by rw [hMass]; exact ENNReal.ofReal_lt_top⟩
  have hE₀ : ∀ᵐ y ∂E₀, ‖y‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hB : E₀ univ ≤ ENNReal.ofReal (144*M^2*K) := by
    rw [hMass]
    exact ENNReal.ofReal_le_ofReal (actual_obstacle_mass_budget hn p pair hs hε hb hM u q hq hqK hu hE).2.2.1
  have hPair := actual_moving_endpoint_pair_budget hn p pair hs hε hb hM u q hq hq₀ hu
    hc hcc hT hTU hsmall hE₀
  change (∫⁻ w in I, P (Real.exp w)) ≤ _ at hPair
  apply add_le_add_right
  unfold fₑ
  have hEeq : (∫⁻ w in I, D₀*P (Real.exp w)) = D₀*(∫⁻ w in I, P (Real.exp w)) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hEeq]
  exact (mul_le_mul_right (hPair.trans (mul_le_mul_right hB _)) D₀).trans_eq (by unfold Cₑ; ac_rfl)

end YauGap.Moving
