module

public import Gap.Geometry.CommonTimeEnergySupport
public import Gap.Moving.ActualTimeSpatialAbsorption
public import Gap.Endpoint.CommonLawMassBudget

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint YauGap.Heat
open scoped ContDiff Topology TensorProduct ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

set_option maxHeartbeats 2400000 in
/-- Integrate the true common W19 over the physical charge for one
measurably sampled line with its own sampling probability. -/
theorem common_time_spatial_absorption (Q : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range Q (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ Q.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1) (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b, h z = 0)
    {e : {x : Amb n // ‖x‖ = Real.sqrt n} → Amb n ⊗[ℝ] Amb n}
    {r : {x : Amb n // ‖x‖ = Real.sqrt n} → ℝ}
    (he : Measurable e) (her : ∀ x, ‖e x‖ = 1) (hr : Measurable r)
    (hr₀ : ∀ x, r x ∈ Icc (0:ℝ) 1) :
    let S := {x : Amb n | ‖x‖ = Real.sqrt n}
    let ν := Q.law.comap (Subtype.val : S → Amb n)
    let μ := volume.restrict (Iic (Real.log T))
    let F := fun w (x : S) => r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).1
    let G := fun w (x : S) => r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).2
    Integrable (Function.uncurry F) (μ.prod ν) ∧
      Integrable (Function.uncurry G) (μ.prod ν) ∧
      (1/1600:ℝ)*(∫ w in Iic (Real.log T),∫ x,F w x ∂ν) ≤
        ∫ w in Iic (Real.log T),∫ x,G w x ∂ν := by
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let ν := Q.law.comap (Subtype.val : S → Amb n)
  let z := Real.log T
  let F := fun w (x : S) => r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).1
  let G := fun w (x : S) => r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).2
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hMap : ν.map (Subtype.val : S → Amb n) = Q.law := by
    exact (map_comap_subtypeVal hS Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  have hMass : (ν.map (Subtype.val : S → Amb n)) univ = ν univ := by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  let : IsFiniteMeasure ν := ⟨by rw [← hMass,hMap]; exact measure_lt_top _ _⟩
  obtain ⟨V,hV,hV₀⟩ := common_time_energy_measurable Q B.hs T B.hU hh
  obtain ⟨w₀,hw₀,K,hK,hVal⟩ := common_time_energy_compact_support Q B.hs ha hab B.hT
    hT₁ B.hU hSmall₁ hh hhC hRange hSupp
  let j := fun y : ℝ × S => (Real.exp y.1,y.2.val,e y.2)
  have hj : Measurable j := (Real.continuous_exp.measurable.comp measurable_fst).prodMk
    ((measurable_subtypeVal.comp measurable_snd).prodMk (he.comp measurable_snd))
  let F₀ := fun y : ℝ × S => r y.2*(V (j y)).1
  let G₀ := fun y : ℝ × S => r y.2*(V (j y)).2
  have hF₀ : Measurable F₀ := (hr.comp measurable_snd).mul (hV.fst.comp hj)
  have hG₀ : Measurable G₀ := (hr.comp measurable_snd).mul (hV.snd.comp hj)
  have heq (w : ℝ) (hw : w ≤ z) (x : S) : F₀ (w,x) = F w x ∧ G₀ (w,x) = G w x := by
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    have hx := hV₀ (Real.exp w) ht x.val (e x)
    have hf : F₀ (w,x) = r x*(V (Real.exp w,x.val,e x)).1 := rfl
    have hg : G₀ (w,x) = r x*(V (Real.exp w,x.val,e x)).2 := rfl
    rw [hf,hg,hx]
    exact ⟨rfl,rfl⟩
  have hZero (w : ℝ) (hw : w ≤ w₀) (x : S) : F₀ (w,x) = 0 ∧ G₀ (w,x) = 0 := by
    have hw' := hw.trans hw₀
    have hh : commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x) = 0 :=
      (hVal w hw' x.val x.2 (e x) (her x)).1 hw
    obtain ⟨hF,hG⟩ := heq w hw' x
    rw [hF,hG]
    unfold F G
    change r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).1 = 0 ∧
      r x*(commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)).2 = 0
    rw [hh]
    simp
  have hBound (w : ℝ) (hw : w ≤ z) (x : S) : ‖F₀ (w,x)‖ ≤ K ∧ ‖G₀ (w,x)‖ ≤ K := by
    have hh := (hVal w hw x.val x.2 (e x) (her x)).2
    change ‖commonMovingTimeEnergyValue Q h (Real.exp w) x.val (e x)‖ ≤ K at hh
    rw [Prod.norm_def] at hh
    obtain ⟨hF,hG⟩ := heq w hw x
    have hR : ‖r x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hr₀ x).1]; exact (hr₀ x).2
    rw [hF,hG]
    unfold F G
    simp only [norm_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hR).trans ((le_max_left _ _).trans hh),
      (mul_le_of_le_one_left (norm_nonneg _) hR).trans ((le_max_right _ _).trans hh)⟩
  have hAt (x : S) : (1/1600:ℝ)*(∫ w in Iic z, F₀ (w,x)) ≤ ∫ w in Iic z, G₀ (w,x) := by
    have hU := (actual_common_projected_time_absorption B hT₁ hCut hSmall₁ hSmall₂
      x.2 (her x) ha le_rfl hh (fun z => (hRange z).1) hSupp).2.2
    have hF : (∫ w in Iic z, F₀ (w,x)) = ∫ w in Iic z, F w x :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw => (heq w hw x).1)
    have hG : (∫ w in Iic z, G₀ (w,x)) = ∫ w in Iic z, G w x :=
      integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw => (heq w hw x).2)
    rw [hF,hG]
    unfold F G
    simp_rw [integral_const_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hU (hr₀ x).1
  have hU := logTime_integral_transfer (σ := ν) hF₀ hG₀ hK hZero hBound hAt
  have hF : (∫ w in Iic z, (∫ x, F₀ (w,x) ∂ν)) = ∫ w in Iic z, (∫ x, F w x ∂ν) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      integral_congr_ae (ae_of_all _ fun x => (heq w hw x).1))
  have hG : (∫ w in Iic z, (∫ x, G₀ (w,x) ∂ν)) = ∫ w in Iic z, (∫ x, G w x ∂ν) :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      integral_congr_ae (ae_of_all _ fun x => (heq w hw x).2))
  rw [hF,hG] at hU
  let μ₀ := volume.restrict (Iic z)
  have hFI : Integrable F₀ (μ₀.prod ν) := logTime_product_integrable hF₀ hK
    (fun w hw x => (hZero w hw x).1) (fun w hw x => (hBound w hw x).1)
  have hGI : Integrable G₀ (μ₀.prod ν) := logTime_product_integrable hG₀ hK
    (fun w hw x => (hZero w hw x).2) (fun w hw x => (hBound w hw x).2)
  have hAE : ∀ᵐ z ∂μ₀.prod ν, z.1 ∈ Iic (Real.log T) := by
    rw [Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Iic)]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  exact ⟨hFI.congr (hAE.mono fun z hz => (heq z.1 hz z.2).1),
    hGI.congr (hAE.mono fun z hz => (heq z.1 hz z.2).2),hU⟩

end YauGap.Geometry
