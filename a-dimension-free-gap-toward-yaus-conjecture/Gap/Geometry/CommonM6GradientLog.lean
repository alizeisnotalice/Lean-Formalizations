module

public import Gap.Geometry.CommonM6Extraction

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 2500000 in
/-- Extraction of both actual common stress gradients from the
positive W19 energy on the unexpanded central band. -/
theorem common_m6_gradient_log (X : CommonPhysicalSources hn p pair s ι)
    {a b c C T : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcc : c ≤ C) (hC' : C ≤ 96*b)
    (B : Transport.Range X (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ X.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b, h z = 0)
    (hPlateau : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → x ∈ centralBand c C s X.scale t →
      h (scalePrimitive X.scale t x/s) = 1)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let σ := X.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let μ := volume.restrict (Iic (Real.log T))
    let τ := weighted ρ
    let W := X.weight
    let H := fun q : ℝ × PhysicalSphere n => commonTimeComponentValues X h r ν (Real.exp q.1) q.2
    let E := ∫ q,(H q).1 ∂μ.prod σ
    (∫⁻ w,∫⁻ x,ENNReal.ofReal ((movingPrimitiveEnergy A X.scale (Real.exp w) x+
      ⟪A x (gradS (X.scale (Real.exp w)) x),gradS (X.scale (Real.exp w)) x⟫_ℝ)/s)
      ∂X.law.restrict (centralBand c C s X.scale (Real.exp w)) ∂μ) ≤ ENNReal.ofReal ((1+97*C)*E) := by
  intro σ μ τ W H E
  let S := PhysicalSphere n
  let L := μ.prod σ
  let G w x := (movingPrimitiveEnergy A X.scale (Real.exp w) x+
      ⟪A x (gradS (X.scale (Real.exp w)) x),gradS (X.scale (Real.exp w)) x⟫_ℝ)/s
  let Q w := centralBand c C s X.scale (Real.exp w)
  have hEi : Integrable (fun p => (H p).1) L :=
    (common_time_component_log X ha hab B hT₁ hCut hSmall₁ hSmall₂ hh hhC hRange hSupp r ν hrm hνm hr hν hB).1
  have hC := hc.trans_le hcc
  have hb := ha.trans_le hab
  have hcOut : a/4 ≤ 96*b := B.hcc
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hS := physicalSphere_measurable n
  have hMap : σ.map (Subtype.val : S → Amb n) = X.law :=
    (map_comap_subtypeVal hS X.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  have hLInt (R : Amb n → ℝ≥0∞) : (∫⁻ x : S,R x.val ∂σ) = ∫⁻ x,R x ∂X.law := by
    rw [← hMap,(MeasurableEmbedding.subtypeVal hS).lintegral_map]
  have hC₁ : 0 ≤ 1+97*C := by positivity
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMeas : MeasurableSet {z : ℝ × S | z.1 ∈ Iic (Real.log T)} :=
    measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hPos (w : ℝ) (hw : w ≤ Real.log T) (x : S) : 0 ≤ (H (w,x)).1 := by
    have htw := ht w hw
    have hSm : (96*b)*(2^52:ℝ)*(Real.exp w)^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htw.1.le htw.2 48) (by positivity)).trans hSmall₁
    have hP := common_time_components_pos X B.hs ha htw.1 (B.time htw).1 hSm h hRange hSupp r ν hr hν hB x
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
  have hSm₁ : C*(2^52:ℝ)*t^48 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by norm_num)) (pow_nonneg ht₀.1.le _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.1.le ht₀.2 48) (by positivity)).trans hSmall₁)
  have hSm₂ : C*(2^196:ℝ)*t^36 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by norm_num)) (pow_nonneg ht₀.1.le _)).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.1.le ht₀.2 36) (by positivity)).trans hSmall₂)
  have hQ : MeasurableSet (Q w) := Transport.band_measurable X B.hs.le c C t
  change (∫⁻ x,ENNReal.ofReal (G w x) ∂X.law.restrict (Q w)) ≤ _
  rw [← lintegral_indicator hQ,← hLInt ((Q w).indicator (fun x => ENNReal.ofReal (G w x)))]
  apply lintegral_mono
  intro x
  change (Q w).indicator (fun x => ENNReal.ofReal (G w x)) x.val ≤
    ENNReal.ofReal ((1+97*C)*(H (w,x)).1)
  by_cases hx : x.val ∈ Q w
  · rw [indicator_of_mem hx]
    apply ENNReal.ofReal_le_ofReal
    have hCut₀ : 4*cutoffTime t ≤ X.U := by
      apply le_trans _ hCut
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow ht₀.1.le ht₀.2 (by norm_num)
    have hHint := hPlateau t ht₀ x.val x.2 hx
    have hG := common_m6_gradient_point X B.hs ht₀.1 (ht₀.2.trans hT₁) (B.time ht₀).1 hCut₀
      hc hcc hSm₁ hSm₂ x.2 h (fun _ => hHint) (r x) (ν x) (hν x) (hr x).1 (hr x).2 (hB x) hx
    have hJ : 0 ≤ ∑ i,r x i*(∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
      weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))) := by
      have hSm : (96*b)*(2^52:ℝ)*t^48 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.1.le ht₀.2 48) (by positivity)).trans hSmall₁
      have hP := common_time_components_pos X B.hs ha ht₀.1 (B.time ht₀).1 hSm h hRange hSupp r ν hr hν hB x
      have hI := hP.1
      change 0 ≤ h (scalePrimitive X.scale t x.val/s)*(∑ i,r x i*(∫ l in Ioc t (cutoffTime t),
        movingHeatTimeDensity t l*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i)))) at hI
      rw [hHint,one_mul] at hI
      exact hI
    exact (le_add_of_nonneg_right hJ).trans hG
  · rw [indicator_of_notMem hx]
    exact bot_le

end YauGap.Geometry
