module
public import Gap.Moving.PhysicalFirstMixedSplit
public import Gap.Moving.PhysicalBandMeasure
public import Gap.Moving.LogDoubleAbsolute

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2600000 in
/-- Integrate the exact first mixed splitting using the original measures. -/
theorem actual_first_mixed_log {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T)
    (hW : Charge W) (hWL : W =ᵐ[weighted ρ] obstacleWeight b (weightedH2Value B.p B.u))
    {F : ℝ → Amb n → ℝ}
    (hF : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      F t x = actualCentralProfile c C (scalePrimitive B.scale t x/s))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    let τ := weighted ρ
    let μ := volume.restrict (Iic (Real.log T))
    let σ := physicalBandLaw B
    let W₀ := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let H t := W₀-sharpHighObstacleWeight s t b B.p B.u (B.scale t)
    let J t x := stressHeatPrimitiveGradient τ (H t) t (cutoffTime t) x
    let χ t := sharpHighMovingCutoff s t (B.scale t)
    let dW := obstacleWeightedGrad b B.p B.u
    let Z w x := h (scalePrimitive B.scale (Real.exp w) x/s)*⟪A x (dW x),J (Real.exp w) x⟫_ℝ
    let E w x := movingProfilePrimitiveError A B.scale h s J (Real.exp w) x
    let D w x := (deriv h (scalePrimitive B.scale (Real.exp w) x/s)/s)*
      movingPrimitiveEnergy A B.scale (Real.exp w) x
    let P w := ∫ x,⟪F (Real.exp w) x • dW x+W x • actualProfileGradient c C s B.scale (Real.exp w) x,
        A x (stressHeatPrimitiveGradient τ (fun y => (1-χ (Real.exp w) y)*W y)
          (Real.exp w) (cutoffTime (Real.exp w)) x)⟫_ℝ ∂τ
    Integrable (fun p : ℝ × PhysicalSphere n => D p.1 p.2.val) (μ.prod σ) →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal |Z w x| ∂τ ∂μ) ≤ ENNReal.ofReal C₁ →
    (∫⁻ w,∫⁻ x,ENNReal.ofReal |E w x| ∂B.law ∂μ) ≤ ENNReal.ofReal C₂ →
      Integrable P μ ∧
      (∫ w,∫ x,D w x ∂B.law ∂μ) ≤ (∫ w,P w ∂μ)+C₁+C₂ := by
  intro τ μ σ W₀ h H J χ dW Z E D P hDi hZ hE
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure B.law := B.finite
  let : IsFiniteMeasure σ := physicalBandLaw_finite B
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  obtain ⟨f,g,hf,hg,hfE,hgE⟩ := actual_first_mixed_borel B hW hWL
  let p := fun y : ℝ × Amb n => (Real.exp y.1,y.2)
  have hp : Measurable p := (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hf₀ : ∀ᵐ w ∂μ, ∀ᵐ x ∂τ, (f ∘ p) (w,x) = Z w x :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw => hfE _ (ht w hw)
  have hg₀ : ∀ᵐ w ∂μ, ∀ᵐ x ∂B.law, (g ∘ p) (w,x) = E w x :=
    (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      (obstacleMeasure_support B.p pair B.u b).mono fun x hx => hgE _ (ht w hw) x hx
  obtain ⟨hZi,hZs,hZb⟩ := logDouble_absolute (hf.comp hp) hf₀ hC₁ hZ
  obtain ⟨hEi,hEs,hEb⟩ := logDouble_absolute (hg.comp hp) hg₀ hC₂ hE
  have hDa : ∀ᵐ w ∂μ, Integrable (D w) B.law := hDi.prod_right_ae.mono fun w hw => by
    rw [← physicalBandLaw_map B]
    exact ((MeasurableEmbedding.subtypeVal (physicalSphere_measurable n)).integrable_map_iff).mpr hw
  have hDs : Integrable (fun w => ∫ x,D w x ∂B.law) μ :=
    hDi.integral_prod_left.congr (ae_of_all _ fun w => integral_physicalBandLaw B (D w))
  have hS : P =ᵐ[μ] (fun w => (∫ x,D w x ∂B.law)+(∫ x,Z w x ∂τ)+(∫ x,E w x ∂B.law)) := by
    filter_upwards [ae_restrict_mem measurableSet_Iic,hDa,hZi,hEi] with w hw hd hz he
    exact physical_first_mixed_split B hW hWL (hF _ (ht w hw)) hz he hd
  have hSum : Integrable (fun w => (∫ x,D w x ∂B.law)+(∫ x,Z w x ∂τ)) μ := hDs.add hZs
  have hPi : Integrable P μ := (hSum.add hEs).congr hS.symm
  refine ⟨hPi,?_⟩
  have hInt : (∫ w,P w ∂μ) = (∫ w,∫ x,D w x ∂B.law ∂μ)+(∫ w,∫ x,Z w x ∂τ ∂μ)+
      (∫ w,∫ x,E w x ∂B.law ∂μ) := by
    rw [integral_congr_ae hS,integral_add hSum hEs,integral_add hDs hZs]
  have hLowerZ : -C₁ ≤ ∫ w,∫ x,Z w x ∂τ ∂μ := by
    have hz := norm_integral_le_integral_norm (fun w => ∫ x,Z w x ∂τ) (μ := μ)
    rw [Real.norm_eq_abs] at hz
    exact neg_le_of_abs_le (hz.trans hZb)
  have hLowerE : -C₂ ≤ ∫ w,∫ x,E w x ∂B.law ∂μ := by
    have he := norm_integral_le_integral_norm (fun w => ∫ x,E w x ∂B.law) (μ := μ)
    rw [Real.norm_eq_abs] at he
    exact neg_le_of_abs_le (he.trans hEb)
  linarith only [hInt,hLowerZ,hLowerE]

end YauGap.Moving
