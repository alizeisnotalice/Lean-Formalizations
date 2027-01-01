module

public import Gap.Geometry.CommonKeptAngleFubini

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace YauGap.Moving YauGap.Endpoint
  YauGap.Selection YauGap.Heat YauGap.Comparison
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 2700000 in
/-- Common W19 with the actual kept angle and the true signed
profile derivative contribution in W20. -/
theorem common_time_component_budget (Q : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range Q (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ Q.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b, h z = 0)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hErr :
      (∫⁻ w in Iic (Real.log T),∫⁻ x,averageTimeIdentityError (weighted ρ) A
        (Q.weight) Q.scale r ν
          (Real.exp w) (cutoffTime (Real.exp w)) x ∂Q.law.restrict (centralBand (a/4) (96*b) s Q.scale (Real.exp w)))
      ≤ ENNReal.ofReal K₀) :
    let S := PhysicalSphere n
    let σ := (Q.law.comap (Subtype.val : PhysicalSphere n → Amb n))
    let μ := volume.restrict (Iic (Real.log T))
    let τ := weighted ρ
    let W₀ := Q.weight
    let H := fun p : ℝ × S => commonTimeComponentValues Q h r ν (Real.exp p.1) p.2
    let L := μ.prod σ
    let E := ∫ p,(H p).1 ∂L
    let I w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)), movingHeatTimeDensity (Real.exp w) l*
      RoundNormal.angularIHat n hn ρ A l ((W*(fun x => h (scalePrimitive Q.scale (Real.exp w) x/s))) ∘ radial n) (W ∘ radial n)
    let D w := ∫ x,(deriv h (scalePrimitive Q.scale (Real.exp w) x/s)/s)*
      movingPrimitiveEnergy A Q.scale (Real.exp w) x ∂Q.law
    let U w x := h (scalePrimitive Q.scale (Real.exp w) x/s)*
      movingPrimitiveEnergy A Q.scale (Real.exp w) x/Q.scale (Real.exp w) x
    0 ≤ E ∧ Integrable I μ ∧ Integrable D μ ∧
      (∫ w,I w ∂μ) ≤ E ∧
      (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂Q.law ∂μ) ≤ ENNReal.ofReal E ∧
      (1/1600:ℝ)*E ≤ (∫ w,I w ∂μ)+(∫ w,D w ∂μ)+((200/49)/((a/4)*s))*K₀ := by
  let S := PhysicalSphere n
  let σ := (Q.law.comap (Subtype.val : PhysicalSphere n → Amb n))
  let μ := volume.restrict (Iic (Real.log T))
  let τ := weighted ρ
  let W₀ := Q.weight
  let H := fun p : ℝ × S => commonTimeComponentValues Q h r ν (Real.exp p.1) p.2
  let L := μ.prod σ
  let E := ∫ p,(H p).1 ∂L
  let I w := ∫ l in Ioc (Real.exp w) (cutoffTime (Real.exp w)), movingHeatTimeDensity (Real.exp w) l*
    RoundNormal.angularIHat n hn ρ A l ((W*(fun x => h (scalePrimitive Q.scale (Real.exp w) x/s))) ∘ radial n) (W ∘ radial n)
  let D w := ∫ x,(deriv h (scalePrimitive Q.scale (Real.exp w) x/s)/s)*
    movingPrimitiveEnergy A Q.scale (Real.exp w) x ∂Q.law
  let U w x := h (scalePrimitive Q.scale (Real.exp w) x/s)*
    movingPrimitiveEnergy A Q.scale (Real.exp w) x/Q.scale (Real.exp w) x
  let j := fun p => (H p).2.2.1
  let u := fun p => (H p).2.2.2.1
  let d := fun p => (H p).2.2.2.2
  let R := fun p => (H p).1-j p-u p
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hS := physicalSphere_measurable n
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hS Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  have hInt (G : Amb n → ℝ) : (∫ x : S,G x.val ∂σ) = ∫ x,G x ∂Q.law := by
    rw [← hMap,(MeasurableEmbedding.subtypeVal hS).integral_map]
  have hLInt (G : Amb n → ℝ≥0∞) : (∫⁻ x : S,G x.val ∂σ) = ∫⁻ x,G x ∂Q.law := by
    rw [← hMap,(MeasurableEmbedding.subtypeVal hS).lintegral_map]
  obtain ⟨hEi,hji,hui,hdi,hRi,hEq,hBound⟩ : Integrable (fun p => (H p).1) L ∧
      Integrable j L ∧ Integrable u L ∧ Integrable d L ∧ Integrable R L ∧
      E = (∫ p,j p ∂L)+(∫ p,R p ∂L)+(∫ p,u p ∂L) ∧
      (1/1600:ℝ)*E ≤ (∫ p,j p ∂L)+(∫ p,R p ∂L)+(∫ p,d p ∂L) :=
    common_time_component_log Q ha hab B hT₁ hCut hSmall₁ hSmall₂ hh hhC hRange hSupp r ν hrm hνm hr hν hB
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMeas : MeasurableSet {z : ℝ × S | z.1 ∈ Iic (Real.log T)} :=
    measurable_fst measurableSet_Iic
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae hMeas]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hb := ha.trans_le hab
  have hPos' (w : ℝ) (hw : w ≤ Real.log T) (x : S) := by
    have htw := ht w hw
    have hsm : (96*b)*(2^52:ℝ)*(Real.exp w)^48 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htw.1.le htw.2 48) (by positivity)).trans hSmall₁
    exact common_time_components_pos Q B.hs ha htw.1 (B.time htw).1 hsm h hRange hSupp r ν hr hν hB x
  have hPos := hMay.mono fun z hz => hPos' z.1 hz z.2
  have hj₀ : 0 ≤ᵐ[L] j := hPos.mono fun _ hz => hz.1
  have hu₀ : 0 ≤ᵐ[L] u := hPos.mono fun _ hz => hz.2.1
  have hR₀ : 0 ≤ᵐ[L] R := hPos.mono fun _ hz => hz.2.2.1
  have hjP : ∀ w ≤ Real.log T, (∫ x : S,j (w,x) ∂σ) = I w := by
    intro w hw
    let t := Real.exp w
    let f := fun x : Amb n => h (scalePrimitive Q.scale t x/s)
    have hf : Charge f := by
      have hm : Measurable (fun q : ℝ × Amb n => h (scalePrimitive Q.scale q.1 q.2/s)) :=
        hh.continuous.measurable.comp (common_primitive_borel Q B.hs).1
      have hMap : Measurable (fun x : Amb n => (t,x)) := measurable_const.prodMk measurable_id
      have hf₀ : Measurable f := by
        change Measurable ((fun q : ℝ × Amb n => h (scalePrimitive Q.scale q.1 q.2/s)) ∘ (fun x => (t,x)))
        exact hm.comp hMap
      refine ⟨hf₀,⟨1,fun x _ => ?_⟩,fun x _ => (hRange _).1⟩
      rw [abs_of_nonneg (show 0 ≤ f x from (hRange _).1)]
      exact (hRange _).2
    exact (common_kept_angle_fubini Q B.hs (ht w hw).1 hW hWL hf r ν hrm hνm hr hν hB).2.symm
  have hdP (w : ℝ) : (∫ x : S,d (w,x) ∂σ) = D w :=
    hInt (fun x => (deriv h (scalePrimitive Q.scale (Real.exp w) x/s)/s)*
      movingPrimitiveEnergy A Q.scale (Real.exp w) x)
  have hjAE : (fun w => ∫ x,j (w,x) ∂σ) =ᵐ[μ] I :=
    (ae_restrict_mem measurableSet_Iic).mono hjP
  have hdAE : (fun w => ∫ x,d (w,x) ∂σ) =ᵐ[μ] D := ae_of_all _ hdP
  have hJI : (∫ p,j p ∂L) = ∫ w,I w ∂μ := by
    rw [integral_prod _ hji]
    exact integral_congr_ae hjAE
  have hDI : (∫ p,d p ∂L) = ∫ w,D w ∂μ := by
    rw [integral_prod _ hdi]
    exact integral_congr_ae hdAE
  have hK : 0 ≤ (200/49)/((a/4)*s) := by have := B.hs; positivity
  have hRE : ENNReal.ofReal (∫ p,R p ∂L) ≤ ENNReal.ofReal (((200/49)/((a/4)*s))*K₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRi hR₀,lintegral_prod _ hRi.aemeasurable.ennreal_ofReal,
      ENNReal.ofReal_mul hK]
    refine le_trans ?_ (mul_le_mul_right hErr _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
    let G := (centralBand (a/4) (96*b) s Q.scale (Real.exp w)).indicator (averageTimeIdentityError τ A W₀ Q.scale r ν
      (Real.exp w) (cutoffTime (Real.exp w)))
    rw [← lintegral_indicator (Transport.band_measurable Q B.hs.le (a/4) (96*b) (Real.exp w))]
    have hSphere := hLInt (fun x => ENNReal.ofReal ((200/49)/((a/4)*s))*G x)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← hSphere]
    apply lintegral_mono
    intro x
    exact (hPos' w hw x).2.2.2.2
  have hR₁ := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp hRE
  have hU₁ : (∫ p,u p ∂L) ≤ E := by
    have hj₁ := integral_nonneg_of_ae hj₀
    have hr₁ := integral_nonneg_of_ae hR₀
    linarith only [hEq,hj₁,hr₁]
  have hUo : (∫⁻ w,∫⁻ x,ENNReal.ofReal (U w x) ∂Q.law ∂μ) = ENNReal.ofReal (∫ p,u p ∂L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hui hu₀,lintegral_prod _ hui.aemeasurable.ennreal_ofReal]
    apply lintegral_congr
    intro w
    exact (hLInt (fun x => ENNReal.ofReal (U w x))).symm
  have he₀ : 0 ≤ E := (integral_nonneg_of_ae hu₀).trans hU₁
  have hJ₁ : (∫ p,j p ∂L) ≤ E := by
    linarith only [hEq,integral_nonneg_of_ae hR₀,integral_nonneg_of_ae hu₀]
  refine ⟨he₀,hji.integral_prod_left.congr hjAE,hdi.integral_prod_left.congr hdAE,
    hJI ▸ hJ₁,hUo ▸ ENNReal.ofReal_le_ofReal hU₁,?_⟩
  change (1/1600:ℝ)*E ≤ (∫ w,I w ∂μ)+(∫ w,D w ∂μ)+((200/49)/((a/4)*s))*K₀
  rw [hJI,hDI] at hBound
  exact hBound.trans (by linarith only [hR₁])

end YauGap.Geometry
