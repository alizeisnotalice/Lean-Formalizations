module

public import Gap.Moving.PhysicalBandMeasure
public import Gap.Moving.ActualTimeComponentLog
public import Gap.Moving.ActualProfileMask

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 3000000 in
/-- The original (W19) estimate with the actual kept angle and the
same spatial derivative pairing as the mixed term of (W20). -/
theorem actual_time_component_budget {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ W : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32) (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    {F : ℝ → Amb n → ℝ} (m : MovingMask B 1 F)
    (hF : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hErr :
      (∫⁻ w in Iic (Real.log T),∫⁻ x,averageTimeIdentityError (weighted ρ) A
        (obstacleWeight b (weightedH2Value B.p B.u)) B.scale r ν
          (Real.exp w) (cutoffTime (Real.exp w)) x ∂B.law.restrict (B.central (Real.exp w)))
      ≤ ENNReal.ofReal K₀) :
    let S := PhysicalSphere n
    let σ := physicalBandLaw B
    let μ := volume.restrict (Iic (Real.log T))
    let τ := weighted ρ
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let H := fun p : ℝ × S => timeComponentValues τ A W₀ B.scale h s r ν (Real.exp p.1) p.2
    let L := μ.prod σ
    let E := ∫ p,(H p).1 ∂L
    let I w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)), movingHeatTimeDensity (Real.exp w) l*
      RoundNormal.angularIHat n hn ρ A l ((W*F (Real.exp w)) ∘ radial n) (W ∘ radial n)
    let D w := ∫ x,(deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
      movingPrimitiveEnergy A B.scale (Real.exp w) x ∂B.law
    let U w x := h (scalePrimitive B.scale (Real.exp w) x/s)*
      movingPrimitiveEnergy A B.scale (Real.exp w) x/B.scale (Real.exp w) x
    0 ≤ E ∧ Integrable I μ ∧ Integrable D μ ∧
      (∫ w,I w ∂μ) ≤ E ∧
      (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂B.law ∂μ) ≤ ENNReal.ofReal E ∧
      (1/1600:ℝ)*E ≤ (∫ w,I w ∂μ)+(∫ w,D w ∂μ)+(8/((c/768)*s))*K₀ := by
  let S := PhysicalSphere n
  let σ := physicalBandLaw B
  let μ := volume.restrict (Iic (Real.log T))
  let τ := weighted ρ
  let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let H := fun p : ℝ × S => timeComponentValues τ A W₀ B.scale h s r ν (Real.exp p.1) p.2
  let L := μ.prod σ
  let E := ∫ p,(H p).1 ∂L
  let I w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)), movingHeatTimeDensity (Real.exp w) l*
    RoundNormal.angularIHat n hn ρ A l ((W*F (Real.exp w)) ∘ radial n) (W ∘ radial n)
  let D w := ∫ x,(deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
    movingPrimitiveEnergy A B.scale (Real.exp w) x ∂B.law
  let U w x := h (scalePrimitive B.scale (Real.exp w) x/s)*
    movingPrimitiveEnergy A B.scale (Real.exp w) x/B.scale (Real.exp w) x
  let j := fun p => (H p).2.2.1
  let u := fun p => (H p).2.2.2.1
  let d := fun p => (H p).2.2.2.2
  let R := fun p => (H p).1-j p-u p
  let : IsFiniteMeasure σ := physicalBandLaw_finite B
  let : IsFiniteMeasure (B.law.comap (Subtype.val : S → Amb n)) := physicalBandLaw_finite B
  obtain ⟨hEi,hji,hui,hdi,hRi,hEq,hBound⟩ : Integrable (fun p => (H p).1) L ∧
      Integrable j L ∧ Integrable u L ∧ Integrable d L ∧ Integrable R L ∧
      E = (∫ p,j p ∂L)+(∫ p,R p ∂L)+(∫ p,u p ∂L) ∧
      (1/1600:ℝ)*E ≤ (∫ p,j p ∂L)+(∫ p,R p ∂L)+(∫ p,d p ∂L) :=
    actual_time_component_log B hc hcc hT₁ hCut hSmall r ν hrm hνm hr hν hB
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMeas : MeasurableSet {z : ℝ × S | z.1 ∈ Iic (Real.log T)} :=
    measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hPos := hMay.mono fun z hz => actual_time_components_pos B hc hcc r ν hr hν hB (ht _ hz) z.2
  have hj₀ : 0 ≤ᵐ[L] j := hPos.mono fun _ hz => hz.1
  have hu₀ : 0 ≤ᵐ[L] u := hPos.mono fun _ hz => hz.2.1
  have hR₀ : 0 ≤ᵐ[L] R := hPos.mono fun _ hz => hz.2.2.1
  have hjP : ∀ w ≤ Real.log T, (∫ x : S,j (w,x) ∂σ) = I w := by
    intro w hw
    let t := Real.exp w
    have ht₀ := ht w hw
    have hKeep := (actual_kept_angle_fubini B ht₀ (ht₀.2.trans hT₁) hW hWL
      (m.bd _ ht₀).charge r ν hrm hνm hr hν hB).2
    refine Eq.trans ?_ hKeep.symm
    apply integral_congr_ae
    apply ae_of_all
    intro x
    have hF₀ : F t x.val = h (scalePrimitive B.scale t x.val/s) := hF _ ht₀ x.val x.2
    change h (scalePrimitive B.scale t x.val/s)*(∑ i,r x i*
      (∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
        weakMovingHeatedAngle n τ A W₀ l x.val (sphereBivector n x.val (ν x i)))) = _
    rw [← hF₀]
  have hdP (w : ℝ) : (∫ x : S,d (w,x) ∂σ) = D w :=
    integral_physicalBandLaw B (fun x => (deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
      movingPrimitiveEnergy A B.scale (Real.exp w) x)
  have hjAE : (fun w => ∫ x,j (w,x) ∂σ) =ᵐ[μ] I :=
    (ae_restrict_mem measurableSet_Iic).mono hjP
  have hdAE : (fun w => ∫ x,d (w,x) ∂σ) =ᵐ[μ] D := ae_of_all _ hdP
  have hJI : (∫ p,j p ∂L) = ∫ w,I w ∂μ := by
    rw [integral_prod _ hji]
    exact integral_congr_ae hjAE
  have hDI : (∫ p,d p ∂L) = ∫ w,D w ∂μ := by
    rw [integral_prod _ hdi]
    exact integral_congr_ae hdAE
  have hK : 0 ≤ 8/((c/768)*s) := by have := B.hs; positivity
  have hRE : ENNReal.ofReal (∫ p,R p ∂L) ≤ ENNReal.ofReal ((8/((c/768)*s))*K₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRi hR₀,lintegral_prod _ hRi.aemeasurable.ennreal_ofReal,
      ENNReal.ofReal_mul hK]
    refine le_trans ?_ (mul_le_mul_right hErr _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    let G := (B.central (Real.exp w)).indicator (averageTimeIdentityError τ A W₀ B.scale r ν
      (Real.exp w) (cutoffTime (Real.exp w)))
    rw [← lintegral_indicator (B.measurable_central (ht w hw))]
    have hSphere := lintegral_physicalBandLaw B (fun x => ENNReal.ofReal (8/((c/768)*s))*G x)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hSphere]
    apply lintegral_mono
    intro x
    exact (actual_time_components_pos B hc hcc r ν hr hν hB (ht w hw) x).2.2.2.2
  have hR₁ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp hRE
  have hU₁ : (∫ p,u p ∂L) ≤ E := by
    have hj₁ := integral_nonneg_of_ae hj₀
    have hr₁ := integral_nonneg_of_ae hR₀
    linarith only [hEq,hj₁,hr₁]
  have hUo : (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂B.law ∂μ) = ENNReal.ofReal (∫ p,u p ∂L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hui hu₀,lintegral_prod _ hui.aemeasurable.ennreal_ofReal]
    apply lintegral_congr
    intro w
    exact (lintegral_physicalBandLaw B (fun x => ENNReal.ofReal (U w x))).symm
  have he₀ : 0 ≤ E := (integral_nonneg_of_ae hu₀).trans hU₁
  have hJ₁ : (∫ p,j p ∂L) ≤ E := by
    linarith only [hEq,integral_nonneg_of_ae hR₀,integral_nonneg_of_ae hu₀]
  refine ⟨he₀,hji.integral_prod_left.congr hjAE,hdi.integral_prod_left.congr hdAE,
    hJI ▸ hJ₁,hUo ▸ ENNReal.ofReal_le_ofReal hU₁,?_⟩
  change (1/1600:ℝ)*E ≤ (∫ w,I w ∂μ)+(∫ w,D w ∂μ)+(8/((c/768)*s))*K₀
  rw [hJI,hDI] at hBound
  exact hBound.trans (by linarith only [hR₁])

end YauGap.Moving
