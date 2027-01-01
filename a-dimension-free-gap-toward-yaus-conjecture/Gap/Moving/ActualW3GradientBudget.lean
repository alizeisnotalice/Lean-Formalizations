module
public import Gap.Moving.ActualTimeComponentBudget

@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry

set_option maxHeartbeats 2600000 in
/-- The two genuine gradients in (W3) on the original central band. -/
theorem actual_W3_gradient_budget {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32) (hSmall : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let σ := physicalBandLaw B
    let μ := volume.restrict (Iic (Real.log T))
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let H := fun p : ℝ × PhysicalSphere n => timeComponentValues τ A W B.scale (actualCentralProfile c C) s r ν
      (Real.exp p.1) p.2
    let E := ∫ p,(H p).1 ∂μ.prod σ
    (∫⁻ w,∫⁻ x,ENNReal.ofReal ((movingPrimitiveEnergy A B.scale (Real.exp w) x+
      ⟪A x (gradS (B.scale (Real.exp w)) x),gradS (B.scale (Real.exp w)) x⟫_ℝ)/s)
      ∂B.law.restrict (centralBand c C s B.scale (Real.exp w)) ∂μ) ≤ ENNReal.ofReal ((1+97*C)*E) := by
  intro σ μ τ W H E
  let S := PhysicalSphere n
  let h := actualCentralProfile c C
  let L := μ.prod σ
  let G w x := (movingPrimitiveEnergy A B.scale (Real.exp w) x+
      ⟪A x (gradS (B.scale (Real.exp w)) x),gradS (B.scale (Real.exp w)) x⟫_ℝ)/s
  let Q w := centralBand c C s B.scale (Real.exp w)
  have hEi : Integrable (fun p => (H p).1) L :=
    (actual_time_component_log B hc hcc hT₁ hCut hSmall r ν hrm hνm hr hν hB).1
  have hC := hc.trans_le hcc
  have hC₁ : 0 ≤ 1+97*C := by positivity
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMeas : MeasurableSet {z : ℝ × S | z.1 ∈ Iic (Real.log T)} :=
    measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hPos (w : ℝ) (hw : w ≤ Real.log T) (x : S) : 0 ≤ (H (w,x)).1 := by
    have hP := actual_time_components_pos B hc hcc r ν hr hν hB (ht w hw) x
    have h₁ : 0 ≤ (H (w,x)).2.2.1 := hP.1
    have h₂ : 0 ≤ (H (w,x)).2.2.2.1 := hP.2.1
    have h₃ : 0 ≤ (H (w,x)).1-(H (w,x)).2.2.1-(H (w,x)).2.2.2.1 := hP.2.2.1
    linarith only [h₁,h₂,h₃]
  have h₁ : (∫⁻ p,ENNReal.ofReal ((1+97*C)*(H p).1) ∂L) = ENNReal.ofReal ((1+97*C)*E) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hEi.const_mul _) (hMay.mono fun p hp =>
      mul_nonneg hC₁ (hPos p.1 hp p.2)),integral_const_mul]
  refine le_trans ?_ h₁.le
  rw [show L = μ.prod σ from rfl,lintegral_prod _ (hEi.const_mul _).aemeasurable.ennreal_ofReal]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  let t := Real.exp w
  have ht₀ := ht w hw
  have hSmall₁ : (768*C)*(2^52:ℝ)*t^48 ≤ 1 := by
    calc
      _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*t^48) :=
        le_mul_of_one_le_left (by have := ht₀.1; positivity) (Real.one_le_exp (by norm_num))
      _ = _ := by ring
      _ ≤ _ := (B.small ht₀).2
  have hSmall₂ : C*(2^196:ℝ)*t^36 ≤ 1 := by
    calc
      _ ≤ (768*C)*(2^196:ℝ)*t^36 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hC]) (by norm_num)) (pow_nonneg ht₀.1.le _)
      _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.1.le ht₀.2 36) (by positivity)).trans hSmall
  obtain ⟨x₀,hx₀⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hv : Measurable (B.scale t) :=
    (actual_spatial_moving_scale hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu ht₀.1
      (by linarith only [(B.small ht₀).1,ht₀.1]) (mem_sphere_zero_iff_norm.mp hx₀)).2.2.1.continuous.measurable
  have hQ : MeasurableSet (Q w) :=
    (measurableSet_le measurable_const hv).inter (measurableSet_le hv measurable_const)
  change (∫⁻ x,ENNReal.ofReal (G w x) ∂B.law.restrict (Q w)) ≤ _
  rw [← lintegral_indicator hQ,← lintegral_physicalBandLaw B ((Q w).indicator (fun x => ENNReal.ofReal (G w x)))]
  apply lintegral_mono
  intro x
  change (Q w).indicator (fun x => ENNReal.ofReal (G w x)) x.val ≤
    ENNReal.ofReal ((1+97*C)*(H (w,x)).1)
  by_cases hx : x.val ∈ Q w
  · rw [indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    have hCut₀ : 4*cutoffTime t ≤ ε^2/32 := by
      apply le_trans _ hCut
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow ht₀.1.le ht₀.2 (by norm_num)
    have hG := actual_W3_extraction hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq B.hq₀ B.hu
      ht₀.1 (ht₀.2.trans hT₁) (B.small ht₀).1 hCut₀ hc hcc hSmall₁ hSmall₂ x.2
      (r x) (ν x) (hν x) (hr x).1 (hr x).2 (hB x) hx
    have hJ : 0 ≤ ∑ i,r x i*(∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
      weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))) := by
      have hP := actual_time_components_pos B hc hcc r ν hr hν hB ht₀ x
      have hd := (actual_central_profile_band hn B.p pair B.hs B.hε B.hb B.hM B.u B.q
        B.hq B.hq₀ B.hu ht₀.1 (B.small ht₀).1 hc hcc hSmall₁ x.2).1 hx
      have hI := hP.1
      change 0 ≤ h (scalePrimitive B.scale t x.val/s)*(∑ i,r x i*(∫ l in Ioc t (cutoffTime t),
        movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i)))) at hI
      change h (scalePrimitive B.scale t x.val/s) = 1 at hd
      rwa [hd,one_mul] at hI
    exact (le_add_of_nonneg_right hJ).trans hG
  · rw [indicator_of_notMem hx]
    exact bot_le

end YauGap.Moving
