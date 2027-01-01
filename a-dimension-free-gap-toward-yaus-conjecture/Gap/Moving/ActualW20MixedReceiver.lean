module
public import Gap.Moving.ActualCutoffMixedMeasurable
public import Gap.Moving.MixedBudgetNormalization
public import Gap.Moving.LogSignedAngular
public import Gap.Moving.ActualTimeComponentBudget

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal NNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

set_option maxHeartbeats 3400000 in
/-- The complete two mixed energies of (W20) with uniform constants. -/
theorem actual_W20_mixed_receiver {ε b M c C : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c) (hcc : c ≤ C) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      ∀ {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
        {hn : 0 < n} {pair : SmoothPair ρ A} {s T : ℝ}
        (B : Band hn pair s ε b M (c/768) (768*C) T)
        (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
        (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
        (hN : (10^9:ℝ)*9 ≤ -Real.log T) (hLog : Real.log (768*C) ≤ 3*(-Real.log T))
        {K E : ℝ} (hqK : ‖weightedH2Value B.p B.q‖^2 ≤ K) (hE₀ : 0 ≤ E)
        (hE : (∫ x,⟪A x (roundH2Gradient B.u x),roundH2Gradient B.u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
        (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
        (hLaw : raw (ρ*W) = B.law) {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
        (hF : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
          F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s)),
        let μ := volume.restrict (Iic (Real.log T))
        let σ := physicalBandLaw B
        let τ := weighted ρ
        let h := actualCentralProfile c C
        let χ t := sharpHighMovingCutoff s t (B.scale t)
        let dW := obstacleWeightedGrad b B.p B.u
        let JH t x := stressHeatPrimitiveGradient τ (fun y => (1-χ t y)*W y) t (cutoffTime t) x
        let JG t x := stressHeatPrimitiveGradient τ (W*F t) t (cutoffTime t) x
        let dG t x := F t x • dW x+W x • actualProfileGradient c C s B.scale t x
        let dH t x := (1-χ t x) • dW x+W x • (-gradS (χ t) x)
        let P w := ∫ x,⟪dG (Real.exp w) x,A x (JH (Real.exp w) x)⟫_ℝ ∂τ
        let Q w := ∫ x,⟪dH (Real.exp w) x,A x (JG (Real.exp w) x)⟫_ℝ ∂τ
        let U w x := h (scalePrimitive B.scale (Real.exp w) x/s)*
          movingPrimitiveEnergy A B.scale (Real.exp w) x/B.scale (Real.exp w) x
        let D w x := (deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
          movingPrimitiveEnergy A B.scale (Real.exp w) x
        Integrable (fun p : ℝ × PhysicalSphere n => D p.1 p.2.val) (μ.prod σ) →
        (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂B.law ∂μ) ≤ ENNReal.ofReal E →
        Integrable P μ ∧ Integrable Q μ ∧
          (∫ w,∫ x,D w x ∂B.law ∂μ)-(∫ w,P w+Q w ∂μ) ≤
            M₀*s*K+M₁*Real.sqrt (s*K)*Real.sqrt (s*K+E) := by
  obtain ⟨d,hd⟩ := smoothTransition_lipschitz
  have hC := hc.trans_le hcc
  let Q₀ := 24*(768*C)*Real.exp 1935000
  let J₀ := 192*(768*C)*Real.exp 1935000+bandHeatConstant (768*C)
  let L₀ := 68*(d:ℝ)/Real.log 2
  let X := auxiliaryCorrectionCoeff ε
  let P₂ := 64*(768*C)*J₀*(289+2*L₀^2)*M^2
  let P₃ := 4*(768*C)*Q₀*X*(6/(13/4)+10/92)*M^2
  let P₇ := 4*(768*C)*Q₀*(1+X*(ε^2/32)^4)*(48/96)*M^2
  let D₀ := P₂/2+P₃/3+P₇/7
  let C₁ := commonBandLength (c/768) (768*C)*(144*M^2)
  let C₂ := (2*((d:ℝ)/(c/96-c/192)+(d:ℝ)/(8*C-4*C)))^2*(768*C)
  let C₃ := L₀*((145/2:ℝ)*(96/95:ℝ)*J₀+(384/191:ℝ)*Real.sqrt (2*Q₀*J₀))
  let M₀ := |(((96/94:ℝ)*bandLogTimeConstant (c/768) (768*C)*(8*Real.exp 2/ε)+C₃/3)*M^2)|
  let A₀ := Real.sqrt C₁*Real.sqrt (2*(768*C)+2*D₀)
  let B₀ := Real.sqrt (C₂*D₀)
  let M₁ := A₀+B₀
  have hC₁ : 0 ≤ C₁ := mul_nonneg (commonBandLength_nonneg (by positivity) (by linarith only [hC,hcc]))
    (by positivity)
  have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
  have hD₀ : 0 ≤ D₀ := by
    have hX : 0 ≤ X := by unfold X auxiliaryCorrectionCoeff; positivity
    unfold D₀ P₂ P₃ P₇ Q₀ J₀ bandHeatConstant
    positivity
  have hA₀ : 0 ≤ A₀ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB₀ : 0 ≤ B₀ := Real.sqrt_nonneg _
  refine ⟨M₀,M₁,abs_nonneg _,add_nonneg hA₀ hB₀,?_⟩
  intro n ρ W A hn pair s T B hT₁ hCut hSmall hN hLog K E hqK hE₀ hE hW hWL hLaw F m hF
  intro μ σ τ h χ dW JH JG dG dH P Q U D hDi hU
  let R := Real.sqrt (s*K)*Real.sqrt (s*K+E)
  have hR : 0 ≤ R := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hK := (sq_nonneg ‖weightedH2Value B.p B.q‖).trans hqK
  have hV₀ : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    calc
      _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*T^48) :=
        le_mul_of_one_le_left (by have := B.hT; positivity) (Real.one_le_exp (by norm_num))
      _ = _ := by ring
      _ ≤ _ := B.hsmall
  have hCut' : 2*cutoffTime T ≤ ε^2/32 := by
    have hl := Real.rpow_nonneg B.hT.le (11/12:ℝ)
    change 0 ≤ cutoffTime T at hl
    linarith only [hl,hCut]
  have hN' : (4*10^9:ℝ) ≤ -Real.log T := by norm_num at hN ⊢; linarith only [hN]
  have hV := actual_primitive_error_log_budget hn B.p pair B.hs hε B.hb hM B.u B.q B.hq B.hq₀ B.hu
    hqK hE B.hT hT₁ B.hc B.hcc B.hTU hCut hV₀ hSmall B.hsmall hN' hLog hd
  have hPrim := actual_profile_mixed_error_log_bound B hc hcc hW hWL hd
  have hWeight := actual_weight_mixed_log_budget B hc hcc hW hWL hqK hE
  let H t := obstacleWeight b (weightedH2Value B.p B.u)-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
  let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
  let e w x := movingProfilePrimitiveError A B.scale h s J (Real.exp w) x
  let z w x := h (scalePrimitive B.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ
  let a := ∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂B.law ∂μ
  let b₀ := ∫⁻ w,∫⁻ x,ENNReal.ofReal
      (‖scalePrimitiveGradient B.scale (Real.exp w) x-J (Real.exp w) x‖^2)
        ∂B.law.restrict (B.central (Real.exp w)) ∂μ
  have hb₀ : b₀ ≤ ENNReal.ofReal (D₀*s^2*K) := hV
  have hN₀ := actual_mixed_budget_normalization B.hs hK hE₀ hD₀ hC₁ hC₂
    (show 0 ≤ 768*C by positivity) hU hb₀
  have hz : (∫⁻ w,∫⁻ x,ENNReal.ofReal |z w x| ∂τ ∂μ) ≤ ENNReal.ofReal (A₀*R) := by
    have hh : (∫⁻ w,∫⁻ x,ENNReal.ofReal |z w x| ∂τ ∂μ) ≤ (ENNReal.ofReal (C₁*K))^(1/2:ℝ)*
        (ENNReal.ofReal (2*(768*C)*s)*a+2*b₀)^(1/2:ℝ) := by
      rw [show C₁*K = commonBandLength (c/768) (768*C)*(144*M^2*K) by unfold C₁; ring]
      exact hWeight
    exact hh.trans hN₀.1
  have he : (∫⁻ w,∫⁻ x,ENNReal.ofReal |e w x| ∂B.law ∂μ) ≤ ENNReal.ofReal (B₀*R) :=
    hPrim.trans hN₀.2
  obtain ⟨hPi,hPb⟩ := actual_first_mixed_log B hW hWL hF
    (mul_nonneg hA₀ hR) (mul_nonneg hB₀ hR) hDi hz he
  have hRaw := actual_cutoff_mixed_budget B hT₁ hCut' hN hLog hqK hE hW hWL hLaw m hd
  have hQb : (∫⁻ w,ENNReal.ofReal |Q w| ∂μ) ≤ ENNReal.ofReal (M₀*s*K) := by
    apply hRaw.trans
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) B.hs.le) hK
  obtain ⟨g,hg,hg₀⟩ := actual_cutoff_mixed_measurable B hW hWL m
  have hg' : (g ∘ Real.exp) =ᵐ[μ] Q :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      hg₀ _ ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  obtain ⟨hQi,hQabs⟩ := signed_log_absolute (hg.comp Real.measurable_exp) hg'
    (mul_nonneg (mul_nonneg (abs_nonneg _) B.hs.le) hK) hQb
  refine ⟨hPi,hQi,?_⟩
  rw [mul_assoc M₁]
  change (∫ w,∫ x,D w x ∂B.law ∂μ)-(∫ w,P w+Q w ∂μ) ≤ M₀*s*K+M₁*R
  rw [integral_add hPi hQi]
  have hQlower : -(M₀*s*K) ≤ ∫ w,Q w ∂μ := by
    have hh := norm_integral_le_integral_norm Q (μ := μ)
    rw [Real.norm_eq_abs] at hh
    exact neg_le_of_abs_le (hh.trans hQabs)
  have hPb' : (∫ w,∫ x,D w x ∂B.law ∂μ) ≤ (∫ w,P w ∂μ)+A₀*R+B₀*R := hPb
  unfold M₁
  linarith only [hPb',hQlower]

end YauGap.Moving
