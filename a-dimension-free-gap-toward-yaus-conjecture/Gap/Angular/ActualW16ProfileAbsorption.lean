module

public import Gap.Angular.ActualW16ProfilePoint
public import Gap.Moving.ActualTimeSpatialAbsorption

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology TensorProduct YauGap.Moving

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Comparison YauGap.Heat

set_option maxHeartbeats 700000 in
set_option maxRecDepth 2300 in
/-- The derivative cost in (W16) is paid by the positive (W19) energy
with the same fixed sampled normal lines. The constant precedes the
dimension, scale, stress, and sampling law. -/
theorem actual_W16_profile_absorption {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ D > 0, ∀ {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
      {hn : 0 < n} {pair : SmoothPair ρ A} {s ε b M T : ℝ}
      (B : Band hn pair s ε b M (c/768) (768*C) T)
      (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ ε^2/32) (hSmall₂ : (768*C)*(2^196:ℝ)*T^36 ≤ 1)
      {ι : Type*} [Fintype ι]
      (r : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → ℝ)
      (ν : {x : Amb n // ‖x‖ = Real.sqrt n} → ι → Amb n)
      (hrm : ∀ i, Measurable (fun x => r x i)) (hνm : ∀ i, Measurable (fun x => ν x i))
      (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1)
      (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
      (hB : ∀ x, ∑ i, r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val),
      let O := {w : ℝ | Real.exp w ≤ T}
      let τ := weighted ρ
      let W := obstacleWeight b (weightedH2Value B.p B.u)
      let dH w x := actualProfileGradient c C s B.scale (Real.exp w) x
      let I w := ∫ x in centralBand (c/1536) (1536*C) s B.scale (Real.exp w), W x*⟪A x (dH w x),dH w x⟫_ℝ ∂τ
      let S := {x : Amb n | ‖x‖ = Real.sqrt n}
      let σ := B.law.comap (Subtype.val : S → Amb n)
      let E w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale (actualCentralProfile c C) s
        (Real.exp w) x.val (sphereBivector n x.val (ν x i))).1
      s*(∫ w in O,I w) ≤ D*(∫ w in Iic (Real.log T),∑ i,∫ x,E w x i ∂σ) := by
  obtain ⟨D,hD,hD'⟩ := actual_profile_deriv_square hc hcC
  have hC := hc.trans_le hcC
  refine ⟨D*(768*C),by positivity,?_⟩
  intro n ρ A hn pair s ε b M T B hT₁ hCut hSmall₂ ι _ r ν hrm hνm hr hν hB
  letI : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  letI : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  let σ := B.law.comap (Subtype.val : S → Amb n)
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let h := actualCentralProfile c C
  let z := Real.log T
  let O := {w : ℝ | Real.exp w ≤ T}
  let dH w x := actualProfileGradient c C s B.scale (Real.exp w) x
  let I w := ∫ x in centralBand (c/1536) (1536*C) s B.scale (Real.exp w), W x*⟪A x (dH w x),dH w x⟫_ℝ ∂τ
  let E w (x : S) i := r x i*(movingTimeEnergyValue τ A W B.scale h s
    (Real.exp w) x.val (sphereBivector n x.val (ν x i))).1
  let e (i : ι) (x : S) := sphereBivector n x.val (ν x i)
  have hm := show O = Iic z from Set.ext fun w => (Real.le_log_iff_exp_le B.hT).symm
  have hS : MeasurableSet S := (isClosed_eq continuous_norm continuous_const).measurableSet
  let : IsFiniteMeasure B.law := B.finite
  have hMap : σ.map (Subtype.val : S → Amb n) = B.law :=
    (map_comap_subtypeVal hS B.law).trans (Measure.restrict_eq_self_of_ae_mem (obstacleMeasure_support B.p pair B.u b))
  let : IsFiniteMeasure σ := ⟨by rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]; exact measure_lt_top _ _⟩
  have hrr (i : ι) (x : S) : r x i ∈ Icc (0:ℝ) 1 :=
    ⟨(hr x).1 i,(Finset.single_le_sum (fun j _ => (hr x).1 j) (Finset.mem_univ i)).trans_eq (hr x).2⟩
  have hem (i : ι) : Measurable (e i) := by
    let j : S → Amb n × Amb n := fun x => (x.val,ν x i)
    have hj : Measurable j :=
      (measurable_subtypeVal : Measurable (Subtype.val : S → Amb n)).prodMk (hνm i)
    have hk := sphereBivector_continuous (n := n) (f := (Prod.fst : Amb n × Amb n → Amb n))
      (g := (Prod.snd : Amb n × Amb n → Amb n)) continuous_fst continuous_snd
    have hkm : Measurable (fun y : Amb n × Amb n => sphereBivector n y.1 y.2) := hk.measurable
    have hjm : Measurable ((fun y : Amb n × Amb n => sphereBivector n y.1 y.2) ∘ j) := hkm.comp hj
    exact hjm
  have he (i : ι) (x : S) : ‖e i x‖ = 1 := norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
  have hsmall : (768*C)*(2^52:ℝ)*T^48 ≤ 1 := by
    calc
      _ ≤ ((768*C)*(2^52:ℝ)*T^48)*Real.exp 1920000 :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num))
      _ = (768*C)*Real.exp 1920000*(2^52:ℝ)*T^48 := by ring
      _ ≤ 1 := B.hsmall
  obtain ⟨hIi,hIE⟩ := actual_W16_profile_energy_integrable hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hT B.hTU hc hcC hsmall
  have hTime (i : ι) : IntegrableOn (fun w => ∫ x,E w x i ∂σ) (Iic z) :=
    (actual_time_spatial_absorption_integrable B hc hcC hT₁ hCut hSmall₂ (hem i) (he i) (hrm i) (hrr i)).1
  have hh : ContDiff ℝ ∞ h := movingCentralProfile_smooth _ _ _ _
  obtain ⟨F,hF,hFe⟩ := actual_moving_time_energy_measurable hn pair B.p B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU hh
  obtain ⟨a,ha,K,hK,hVal⟩ := actual_time_energy_compact_support hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu B.hT hT₁ B.hTU hc hcC hsmall
  have hSpace (w : ℝ) (hw : w ∈ Iic z) (i : ι) : Integrable (fun x => E w x i) σ := by
    have ht : Real.exp w ∈ Ioc 0 T := ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
    let f := fun x : S => r x i*(F (Real.exp w,x.val,e i x)).1
    have hfm : Measurable f := (hrm i).mul (hF.fst.comp (measurable_const.prodMk (measurable_subtypeVal.prodMk (hem i))))
    have hfe (x : S) : f x = E w x i := by
      unfold f E
      rw [hFe (Real.exp w) ht x.val x.2 (e i x)]
      rfl
    refine (integrable_const K).mono' (hfm.aestronglyMeasurable.congr (ae_of_all _ hfe)) (ae_of_all _ fun x => ?_)
    have hVal' := (hVal w hw x.val x.2 (e i x) (he i x)).2
    rw [Prod.norm_def] at hVal'
    unfold E
    rw [norm_mul,Real.norm_of_nonneg (hrr i x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hrr i x).2).trans ((le_max_left _ _).trans hVal')
  have hPoint (w : ℝ) (hw : w ∈ Iic z) (x : S) :
      s*⟪A x.val (dH w x.val),dH w x.val⟫_ℝ ≤ (D*(768*C))*(∑ i,E w x i) :=
    actual_profile_angle_pointwise hc hcC B hsmall hD.le hD' x.2 (r x) (ν x) (hr x).1 (hr x).2
      (hν x) (hB x) ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  change s*(∫ w in O,I w) ≤ (D*(768*C))*(∫ w in Iic z,∑ i,∫ x,E w x i ∂σ)
  change IntegrableOn I O at hIi
  rw [hm] at hIi ⊢
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (hIi.const_mul s) ((integrable_finsetSum _ fun i _ => hTime i).const_mul _)
    ((ae_restrict_mem measurableSet_Iic).mono fun w hw => ?_)
  have hw' : w ∈ O := hm.symm ▸ hw
  let hAw (x : Amb n) : ℝ := ⟪A x (dH w x),dH w x⟫_ℝ
  have hLeft : Integrable hAw B.law := by
    simpa only [Band.law,Band.scale,hAw,dH] using (hIE w hw').1
  have hLeftMap : Integrable hAw (σ.map (Subtype.val : S → Amb n)) := hMap.symm ▸ hLeft
  have hLeft' : Integrable (hAw ∘ (Subtype.val : S → Amb n)) σ :=
    hLeftMap.comp_measurable measurable_subtypeVal
  have hRe : I w = ∫ x : S,hAw x.val ∂σ := by
    have heq : I w = ∫ x,hAw x ∂B.law := by
      simpa only [I,Band.law,Band.scale,hAw,dH,τ,W] using (hIE w hw').2
    rw [heq,← hMap,
      integral_map measurable_subtypeVal.aemeasurable hLeftMap.aestronglyMeasurable]
  change s*I w ≤ (D*(768*C))*(∑ i,∫ x,E w x i ∂σ)
  rw [hRe,← integral_finsetSum _ (fun i _ => hSpace w hw i),← integral_const_mul,← integral_const_mul]
  exact integral_mono (hLeft'.const_mul s) ((integrable_finsetSum _ (fun i _ => hSpace w hw i)).const_mul _) (hPoint w hw)

end YauGap.Geometry
