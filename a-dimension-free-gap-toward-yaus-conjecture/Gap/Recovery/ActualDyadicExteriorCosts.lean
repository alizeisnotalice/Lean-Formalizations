module
public import Gap.Endpoint.DyadicExteriorFromSlices
public import Gap.Endpoint.WeakExteriorTermwise
public import Gap.Recovery.RecoveryBracket
public import Gap.Endpoint.OverlapStressCost

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Mixed InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

/-- Dominate an unweighted dyadic integration by the original weighted
retained recovery bracket, with a measurable cost chosen on each row. -/
theorem dyadic_integral_dom_recoveryBracket (R : Finset ℕ) (T : ℝ)
    (m : ℕ→ℝ≥0∞) {C B : ℝ≥0∞} (U : ℕ→ℝ→ℝ≥0∞)
    (hm : ∀ i,Measurable (U i)) (hU : recoveryBracket R m T U≤B)
    (F : ℕ×ℝ→ℝ≥0∞)
    (hF : ∀ i∈R,∀ t∈Ioc 0 T,F (i,t)≤C*m i*U i t) :
    (∫⁻ z,F z ∂dyadicLogTime R T)≤C*B := by
  let G (z : ℕ×ℝ) := m z.1*(C*U z.1 z.2)
  have hG : Measurable G := measurable_from_prod_countable_right fun i=>((hm i).const_mul C).const_mul (m i)
  apply dyadic_slice_cost_of_measurable_dom R T F G hG
  · intro i hi t ht
    exact (hF i hi t ht).trans_eq (by unfold G; ac_rfl)
  · have he : (∑ i∈R,∫⁻ t,G (i,t) ∂logTime T) =
        recoveryBracket R m T (fun i t=>C*U i t) := by
      unfold recoveryBracket
      apply Finset.sum_congr rfl
      intro i hi
      change (∫⁻ t,m i*(C*U i t) ∂logTime T)=_
      rw [lintegral_const_mul _ ((hm i).const_mul C)]
    rw [he,recoveryBracket_const_mul R m T (fun i _=>hm i) C]
    exact mul_le_mul' le_rfl hU

/-- Assemble true physical P24 time-slice forms and their exterior
derivatives. Three separate local bounds are integrated in the original
amplitude-weighted recovery measure; no measurability of L² choices is
needed, only the genuine joint Borel representatives. -/
theorem dyadic_exterior_actual_three_costs (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    (R : Finset ℕ) (T : ℝ) (m : ℕ→ℝ)
    (hm : ∀ i,0≤m i)
    (Q : Amb n×(ℕ×ℝ)→Amb n) (D : Amb n×(ℕ×ℝ)→TensorCoordinates n)
    (hQm : Measurable Q) (hDm : Measurable D)
    (q : ℕ×ℝ→Form n) (d : ℕ×ℝ→Two n)
    (hq : ∀ i∈R,∀ t∈Ioc 0 T,⇑(q (i,t))=ᵐ[round n] fun x=>Q (x,i,t))
    (hd : ∀ i∈R,∀ t∈Ioc 0 T,⇑(d (i,t))=ᵐ[round n] fun x=>D (x,i,t))
    (hExt : ∀ i∈R,∀ t∈Ioc 0 T,Exterior (q (i,t)) (d (i,t)))
    {C₀ C₁ C₂ B₀ B₁ B₂ : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hB₀ : 0≤B₀) (hB₁ : 0≤B₁) (hB₂ : 0≤B₂)
    (U₀ U₁ U₂ : ℕ→ℝ→ℝ) (hU₀ : ∀ i,Measurable (U₀ i)) (hU₁ : ∀ i,Measurable (U₁ i))
    (hU₂ : ∀ i,Measurable (U₂ i))
    (hB₀' : recoveryBracket R (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal (U₀ i t))≤ENNReal.ofReal B₀)
    (hB₁' : recoveryBracket R (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal (U₁ i t))≤ENNReal.ofReal B₁)
    (hB₂' : recoveryBracket R (fun i=>ENNReal.ofReal (m i)) T (fun i t=>ENNReal.ofReal (U₂ i t))≤ENNReal.ofReal B₂)
    (hV : ∀ i∈R,∀ t∈Ioc 0 T,‖q (i,t)‖^2≤C₀*(m i*U₀ i t))
    (hA : ∀ i∈R,∀ t∈Ioc 0 T,intrinsic ρ A (q (i,t))≤C₁*(m i*U₁ i t))
    (hD : ∀ i∈R,∀ t∈Ioc 0 T,‖d (i,t)‖^2≤C₂*(m i*U₂ i t)) :
    ∃ F : DyadicExteriorFamily n R T,F.form=Q ∧ F.derivative=D ∧
      (∫ z,‖F.form z‖^2 ∂(round n).prod (dyadicLogTime R T))≤C₀*B₀ ∧
      (∫ z,⟪A z.1 (F.form z),F.form z⟫_ℝ ∂(weighted ρ).prod (dyadicLogTime R T))≤C₁*B₁ ∧
      (∫ z,‖F.derivative z‖^2 ∂(round n).prod (dyadicLogTime R T))≤C₂*B₂ := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  let ν := dyadicLogTime R T
  let m₀ i := ENNReal.ofReal (m i)
  have hDom (C B : ℝ) (hC : 0≤C) (U : ℕ→ℝ→ℝ) (hU : ∀ i,Measurable (U i))
      (hB : recoveryBracket R m₀ T (fun i t=>ENNReal.ofReal (U i t))≤ENNReal.ofReal B)
      (F : ℕ×ℝ→ℝ) (hF : ∀ i∈R,∀ t∈Ioc 0 T,F (i,t)≤C*(m i*U i t)) :
      (∫⁻ z,ENNReal.ofReal (F z) ∂ν)≤ENNReal.ofReal (C*B) := by
    rw [ENNReal.ofReal_mul hC]
    apply dyadic_integral_dom_recoveryBracket R T m₀ (fun i t=>ENNReal.ofReal (U i t))
      (fun i=>(hU i).ennreal_ofReal) hB (fun z=>ENNReal.ofReal (F z))
    intro i hi t ht
    change ENNReal.ofReal (F (i,t))≤ENNReal.ofReal C*ENNReal.ofReal (m i)*ENNReal.ofReal (U i t)
    rw [mul_assoc,← ENNReal.ofReal_mul (hm i),← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hF i hi t ht)
  have hV' := hDom C₀ B₀ hC₀ U₀ hU₀ hB₀' (fun z=>‖q z‖^2) hV
  have hD' := hDom C₂ B₂ hC₂ U₂ hU₂ hB₂' (fun z=>‖d z‖^2) hD
  have hA' := hDom C₁ B₁ hC₁ U₁ hU₁ hB₁' (fun z=>intrinsic ρ A (q z)) hA
  obtain ⟨F,hF,hFD,hV₁,hD₁⟩ := dyadic_exterior_from_slices R Q D hQm hDm q d hq hd hExt
    (mul_nonneg hC₀ hB₀) (mul_nonneg hC₂ hB₂) hV' hD'
  refine ⟨F,hF,hFD,hV₁,?_,hD₁⟩
  let Z (z : Amb n×(ℕ×ℝ)) := ⟪A z.1 (Q z),Q z⟫_ℝ
  have hAQ : Measurable (fun z : Amb n×(ℕ×ℝ)=>A z.1 (Q z)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((pair.2.1.continuous.measurable.comp measurable_fst).prodMk hQm)
  have hInn : Continuous (fun p : Amb n×Amb n=>⟪p.1,p.2⟫_ℝ) := continuous_fst.inner continuous_snd
  have hZm : Measurable Z := hInn.measurable.comp (hAQ.prodMk hQm)
  have hZ₀ : ∀ᵐ z ∂(weighted ρ).prod ν,0≤Z z := by
    have hA₀ : ∀ᵐ z ∂(weighted ρ).prod ν,∀ v,0≤⟪A z.1 v,v⟫_ℝ :=
      Measure.quasiMeasurePreserving_fst.ae (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1)
    exact hA₀.mono fun z hz=>hz (Q z)
  have hQ' : ∀ᵐ t ∂ν,⇑(q t)=ᵐ[weighted ρ] fun x=>Q (x,t) :=
    (ae_dyadic_logTime_mem R T).mono fun t ht=>
      (withDensity_absolutelyContinuous _ _) (hq t.1 ht.1 t.2 ht.2)
  have hZE : (∫⁻ z,ENNReal.ofReal (Z z) ∂(weighted ρ).prod ν) =
      ∫⁻ t,ENNReal.ofReal (intrinsic ρ A (q t)) ∂ν := by
    rw [lintegral_prod_symm _ hZm.ennreal_ofReal.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hQ'] with t ht
    have hI := weak_stress_energy_integrable pair ((Lp.memLp (q t)).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le)
    unfold intrinsic
    rw [ofReal_integral_eq_lintegral_ofReal hI (pair.2.2.1.2.2.2.1.mono fun _ hx=>hx.2.2.1 _)]
    apply lintegral_congr_ae
    filter_upwards [ht] with x hx
    change ENNReal.ofReal (Z (x,t))=ENNReal.ofReal ⟪A x (q t x),q t x⟫_ℝ
    unfold Z
    rw [hx]
  have hZfin := hZE.trans_le hA'
  have hZI : Integrable Z ((weighted ρ).prod ν) :=
    ⟨hZm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hZ₀).mpr (hZfin.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [hF]
  change (∫ z,Z z ∂(weighted ρ).prod ν)≤C₁*B₁
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁ hB₁)).mp
    ((ofReal_integral_eq_lintegral_ofReal hZI hZ₀).trans_le hZfin)

end YauGap.Recovery
