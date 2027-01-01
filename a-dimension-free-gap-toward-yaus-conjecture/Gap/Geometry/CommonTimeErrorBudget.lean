module

public import Gap.Geometry.CommonTimeErrorBand
public import Gap.Geometry.CommonTimeErrorEndpoint
public import Gap.Angular.MeasurableNormalLaw

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ENNReal TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 1500000 in
/-- The true common (W.18a) time error under any normalized finite
law of unit tangent normals, including the complementary-stress law. -/
theorem common_time_error_budget (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ Q.U) (hCut : 4*cutoffTime T ≤ Q.U)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hSmall : C₀*(2^196 : ℝ)*T^36 ≤ 1)
    {κ : Type*} [Fintype κ]
    (r : {x : Amb n // ‖x‖ = Real.sqrt n} → κ → ℝ)
    (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → κ → Amb n)
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0) :
    let τ := weighted ρ
    let v := Q.scale
    let W := Q.weight
    let σ := fun t => Q.law.restrict (centralBand c₀ C₀ s v t)
    let D := (24*C₀*Real.exp 1935000)*s
    let K₀ := ∫ x,W x ∂τ
    let K₂ := commonCorrectionMass Q
    let C₇ := ENNReal.ofReal (3*(C₀*s)*96^2*48*(D*(K₀+K₂*Q.U^4)/96))
    let C₃ := ENNReal.ofReal (3*(C₀*s)*96^2*10*(D*K₂/92))
    let Cₑ := ENNReal.ofReal (3*(C₀*s))*ENNReal.ofReal 96*
      ENNReal.ofReal (commonPositivePrimitiveConstant c₀ C₀*s)*
        ENNReal.ofReal (∫ x,commonRelativeStrain Q x ∂τ)
    (∫⁻ w in Iic (Real.log T),∫⁻ x,averageTimeIdentityError τ A W v r ν (Real.exp w)
      (cutoffTime (Real.exp w)) x ∂σ (Real.exp w)) ≤
      C₇*ENNReal.ofReal (T^7/7)+C₃*ENNReal.ofReal (T^3/3)+Cₑ := by
  let τ := weighted ρ
  let U := Q.U
  let W := Q.weight
  let v := Q.scale
  let σ := fun t => (Q.law).restrict (centralBand c₀ C₀ s v t)
  let E := commonRelativeStrain Q
  let E₀ := τ.withDensity fun y => ENNReal.ofReal (E y)
  let D := (24*C₀*Real.exp 1935000)*s
  let K₀ := ∫ x,W x ∂τ
  let K₂ := commonCorrectionMass Q
  let C₇ := ENNReal.ofReal (3*(C₀*s)*96^2*48*(D*(K₀+K₂*U^4)/96))
  let C₃ := ENNReal.ofReal (3*(C₀*s)*96^2*10*(D*K₂/92))
  let D₀ := ENNReal.ofReal (3*(C₀*s))
  let Cₑ := D₀*ENNReal.ofReal 96*ENNReal.ofReal (commonPositivePrimitiveConstant c₀ C₀*s)*
    ENNReal.ofReal (∫ x,E x ∂τ)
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
    exact common_time_error_band Q hs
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
  have hPair := common_time_error_endpoint Q hs hc hcc hT hTU hsmall
  change (∫⁻ w in I,P (Real.exp w)) ≤ _ at hPair
  refine add_le_add le_rfl ?_
  unfold fₑ
  have hEeq : (∫⁻ w in I,D₀*P (Real.exp w)) = D₀*(∫⁻ w in I,P (Real.exp w)) :=
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  rw [hEeq]
  exact (mul_le_mul_right hPair D₀).trans_eq (by unfold Cₑ; ac_rfl)

end YauGap.Geometry
