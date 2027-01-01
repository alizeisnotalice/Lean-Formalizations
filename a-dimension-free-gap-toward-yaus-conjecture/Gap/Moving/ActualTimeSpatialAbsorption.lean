module

public import Gap.Moving.ActualTimeEnergyCompactSupport
public import Gap.Moving.ActualTimeAbsorptionLog
public import Gap.Moving.LogTimeFubini
public import Gap.Core.Comparison.Mask

@[expose] public noncomputable section

open MeasureTheory Set Filter Function TensorProduct InnerProductSpace
open scoped ContDiff TensorProduct InnerProductSpace YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison

set_option maxHeartbeats 2600000 in
/-- Literal integration of W19 in both variables for any one of the
measurably sampled normal lines, with its actual sampling probability. -/
theorem actual_time_spatial_absorption_integrable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hSmall₂ : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    {e : {x : Amb n // ‖x‖ = Real.sqrt n} → Amb n ⊗[ℝ] Amb n}
    {r : {x : Amb n // ‖x‖ = Real.sqrt n} → ℝ}
    (he : Measurable e) (her : ∀ x, ‖e x‖ = 1) (hr : Measurable r) (hr₀ : ∀ x, r x ∈ Icc (0:ℝ) 1) :
    let S := {x : Amb n | ‖x‖ = Real.sqrt n}
    let ν := B.law.comap (Subtype.val : S → Amb n)
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let F := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).1
    let G := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).2
    IntegrableOn (fun w => ∫ x, F w x ∂ν) (Iic (Real.log T)) ∧
    IntegrableOn (fun w => ∫ x, G w x ∂ν) (Iic (Real.log T)) ∧
      (1/1600:ℝ)*(∫ w in Iic (Real.log T), (∫ x, F w x ∂ν)) ≤
        ∫ w in Iic (Real.log T), (∫ x, G w x ∂ν) := by
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let ν := B.law.comap (Subtype.val : S → Amb n)
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let z := Real.log T
  let F := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).1
  let G := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).2
  let : IsFiniteMeasure B.law := B.finite
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hMap : ν.map (Subtype.val : S → Amb n) = B.law := by
    exact (map_comap_subtypeVal hS B.law).trans
      (Measure.restrict_eq_self_of_ae_mem (obstacleMeasure_support B.p pair B.u b))
  have hMass : (ν.map (Subtype.val : S → Amb n)) univ = ν univ := by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  let : IsFiniteMeasure ν := ⟨by rw [← hMass,hMap]; exact measure_lt_top _ _⟩
  have h₁ : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    have hcC := hc.trans_le hcc
    calc
      _ ≤ Real.exp 1920000*((768*C)*(2^52:ℝ)*T^48) :=
        le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
      _ = (768*C)*Real.exp 1920000*(2^52:ℝ)*T^48 := by ring
      _ ≤ 1 := B.hsmall
  have hh : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  obtain ⟨V,hV,hV₀⟩ := actual_moving_time_energy_measurable hn pair B.p B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU hh
  obtain ⟨a,ha,K,hK,hVal⟩ := actual_time_energy_compact_support hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hT hT₁ B.hTU hc hcc h₁
  let j := fun y : ℝ × S => (Real.exp y.1,y.2.val,e y.2)
  have hj : Measurable j := (Real.continuous_exp.measurable.comp measurable_fst).prodMk
    ((measurable_subtypeVal.comp measurable_snd).prodMk (he.comp measurable_snd))
  let F₀ := fun y : ℝ × S => r y.2*(V (j y)).1
  let G₀ := fun y : ℝ × S => r y.2*(V (j y)).2
  have hF₀ : Measurable F₀ := (hr.comp measurable_snd).mul (hV.fst.comp hj)
  have hG₀ : Measurable G₀ := (hr.comp measurable_snd).mul (hV.snd.comp hj)
  have heq (w : ℝ) (hw : w ≤ z) (x : S) : F₀ (w,x) = F w x ∧ G₀ (w,x) = G w x := by
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    have hx := hV₀ (Real.exp w) ht x.val x.2 (e x)
    have hf : F₀ (w,x) = r x*(V (Real.exp w,x.val,e x)).1 := rfl
    have hg : G₀ (w,x) = r x*(V (Real.exp w,x.val,e x)).2 := rfl
    rw [hf,hg,hx]
    exact ⟨rfl,rfl⟩
  have hZero (w : ℝ) (hw : w ≤ a) (x : S) : F₀ (w,x) = 0 ∧ G₀ (w,x) = 0 := by
    have hw' := hw.trans ha
    have hh : movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x) = 0 :=
      (hVal w hw' x.val x.2 (e x) (her x)).1 hw
    obtain ⟨hF,hG⟩ := heq w hw' x
    rw [hF,hG]
    unfold F G
    change r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).1 = 0 ∧
      r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).2 = 0
    rw [hh]
    simp
  have hBound (w : ℝ) (hw : w ≤ z) (x : S) : ‖F₀ (w,x)‖ ≤ K ∧ ‖G₀ (w,x)‖ ≤ K := by
    have hh := (hVal w hw x.val x.2 (e x) (her x)).2
    change ‖movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)‖ ≤ K at hh
    rw [Prod.norm_def] at hh
    obtain ⟨hF,hG⟩ := heq w hw x
    have hR : ‖r x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hr₀ x).1]; exact (hr₀ x).2
    rw [hF,hG]
    unfold F G
    simp only [norm_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hR).trans ((le_max_left _ _).trans hh),
      (mul_le_of_le_one_left (norm_nonneg _) hR).trans ((le_max_right _ _).trans hh)⟩
  have hAt (x : S) : (1/1600:ℝ)*(∫ w in Iic z, F₀ (w,x)) ≤ ∫ w in Iic z, G₀ (w,x) := by
    have hU := actual_time_absorption_log_domain hn B.p pair B.hs B.hε B.hb B.hM B.u B.q B.hq
      B.hq₀ B.hu B.hT hT₁ B.hTU hCut hc hcc h₁ hSmall₂ x.2 (her x)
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
  refine ⟨hFI.integral_prod_left.congr ?_,hGI.integral_prod_left.congr ?_,hU⟩
  · exact (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      integral_congr_ae (ae_of_all _ fun x => (heq w hw x).1)
  · exact (ae_restrict_mem measurableSet_Iic).mono fun w hw =>
      integral_congr_ae (ae_of_all _ fun x => (heq w hw x).2)

/-- W19 integrated against the actual spatial sampling law. -/
theorem actual_time_spatial_absorption {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M c C T : ℝ}
    (B : Band hn pair s ε b M (c/768) (768*C) T) (hc : 0 < c) (hcc : c ≤ C)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hSmall₂ : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
    {e : {x : Amb n // ‖x‖ = Real.sqrt n} → Amb n ⊗[ℝ] Amb n}
    {r : {x : Amb n // ‖x‖ = Real.sqrt n} → ℝ}
    (he : Measurable e) (her : ∀ x, ‖e x‖ = 1) (hr : Measurable r) (hr₀ : ∀ x, r x ∈ Icc (0:ℝ) 1) :
    let S := {x : Amb n | ‖x‖ = Real.sqrt n}
    let ν := B.law.comap (Subtype.val : S → Amb n)
    let τ := weighted ρ
    let W := obstacleWeight b (weightedH2Value B.p B.u)
    let h := actualCentralProfile c C
    let F := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).1
    let G := fun w (x : S) => r x*(movingTimeEnergyValue τ A W B.scale h s (Real.exp w) x.val (e x)).2
    (1/1600:ℝ)*(∫ w in Iic (Real.log T), (∫ x, F w x ∂ν)) ≤
      ∫ w in Iic (Real.log T), (∫ x, G w x ∂ν) := by
  exact (actual_time_spatial_absorption_integrable B hc hcc hT₁ hCut hSmall₂ he her hr hr₀).2.2

end YauGap.Moving
