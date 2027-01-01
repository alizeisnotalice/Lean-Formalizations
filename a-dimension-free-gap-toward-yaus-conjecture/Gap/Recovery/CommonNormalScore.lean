module

public import Gap.Recovery.AnnulusTimeActual

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Moving Endpoint Metric
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem normalHeatScore_measurable (n : ℕ) (hn : 0 < n) {A : Amb n → End n}
    (hA : Continuous A) (x : Amb n) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℝ × Amb n → ℝ, Measurable N ∧
      ∀ t ≥ a, ∀ y, N (t,y) = normalHeatScore A t x y := by
  let K : ℝ × Amb n → ℝ := fun p => kernel n p.1 x p.2
  let G : ℝ × Amb n → Amb n := fun p => series n 0 1 p.1 (coord x p.2) • gradS (coord x) p.2
  let N : ℝ × Amb n → ℝ := fun p => ⟪complement A p.2 (G p),G p⟫_ℝ / K p
  refine ⟨N,?_,?_⟩
  · have hK : Measurable K := (measurable_round_kernel n).comp
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have hSeries : Measurable (fun p : ℝ × Amb n => series n 0 1 p.1 (coord x p.2)) := by
      unfold series
      exact Measurable.tsum fun k => (term_continuous n 0 1 k).measurable.comp
        (measurable_fst.prodMk ((coord_smooth x).continuous.measurable.comp measurable_snd))
    have hGrad := (contDiff_gradS (coord_smooth x)).continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ℝ × Amb n → Amb n))
    have hG : Measurable G := hSeries.smul hGrad
    have hB : Measurable (fun p : ℝ × Amb n => complement A p.2) :=
      (continuous_complement hA).measurable.comp measurable_snd
    have hEval : Continuous (fun q : End n × Amb n => q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have hInner : Continuous (fun q : Amb n × Amb n => ⟪q.1,q.2⟫_ℝ) :=
      continuous_fst.inner continuous_snd
    exact (hInner.measurable.comp ((hEval.measurable.comp (hB.prodMk hG)).prodMk hG)).div hK
  · intro t ht y
    simp only [N,G,K,normalHeatScore,heatKernel_gradS_zonal hn
      (ha.trans_le ht) x y]

theorem normalHeatScore_weighted_measurable (hn : 0 < n) {ρ : Amb n → ℝ}
    {A : Amb n → End n} (h : SmoothPair ρ A) {f : Amb n → ℝ} (hf : Measurable f)
    (x : Amb n) {a b : ℝ} (ha : 0 < a) :
    AEStronglyMeasurable (fun t => ∫ y, normalHeatScore A t x y*f y ∂weighted ρ)
      (volume.restrict (Ioc a b)) := by
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  obtain ⟨N,hN,hEq⟩ := normalHeatScore_measurable n hn h.2.1.continuous x ha
  have hh := (hN.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := weighted ρ)
  apply hh.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    change N (t,y)*f y = normalHeatScore A t x y*f y
    rw [hEq t ht.1.le y]

theorem symmetric_source_Lop_eq_heat (hn : 0 < n) {ρ f : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    (∫ y, Lop A (kernel n t x) y * f y ∂weighted ρ) =
      heatApply (kernel n) t (fun y => ρ y*Lop A f y) x := by
  let K := kernel n t x
  have hK := kernel_slice hn ht x
  have hE : mixedEnergy (weighted ρ) A K f = mixedEnergy (weighted ρ) A f K := by
    unfold mixedEnergy
    apply integral_congr_ae
    apply (h.2.2.1.2.2.2.1).mono
    intro y hy
    change ⟪A y (gradient K y),gradient f y⟫_ℝ = ⟪A y (gradient f y),gradient K y⟫_ℝ
    rw [hy.2.1, real_inner_comm]
  calc
    _ = mixedEnergy (weighted ρ) A K f := by
      rw [mixedEnergy_eq_integral_Lop hn h hK hf]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    _ = mixedEnergy (weighted ρ) A f K := hE
    _ = _ := by
      rw [mixedEnergy_eq_integral_Lop hn h hf hK,weighted_integral_eq_mul h,heatApply,ite_eq_right ht.ne']
      exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp [K]; ring)

/-- Integrated normal score on one heat band. The two numerical inputs
are the upper heat density and the signed differentiated source of the
smooth majorant, exactly the quantities supplied by the moving weight. -/
theorem actual_common_normalScore_band (hn : 0 < n)
    {ρ f F : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hf : ContDiff ℝ ∞ f) (hF : Measurable F)
    (hDom : ∀ᵐ y ∂weighted ρ, 0 ≤ F y ∧ F y ≤ f y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {l Q : ℝ} (hl : 0 < l) (hQ : 0 ≤ Q)
    (hHeat : ∀ t ∈ Icc l (2*l), heatApply (kernel n) t (fun y => ρ y*f y) x ≤ Q)
    (hCurrent : ∀ t ∈ Icc l (2*l),
      heatApply (kernel n) t (fun y => ρ y*Lop A f y) x ≤ Q/l) :
    (∫ t in l..2*l, ∫ y, normalHeatScore A t x y*F y ∂weighted ρ) ≤ (5/2)*Q := by
  let τ := weighted ρ
  let H := fun t => heatApply (kernel n) t (fun y => ρ y*f y) x
  let HD := fun t => heatApply (kernel n) t (lapS (fun y => ρ y*f y)) x
  have hHf : ContDiff ℝ ∞ (fun y => ρ y*f y) := h.1.mul hf
  have hH (t : ℝ) (ht : t ∈ Icc l (2*l)) : 0 ≤ H t := by
    change 0 ≤ heatApply (kernel n) t (fun y => ρ y*f y) x
    rw [← stressHeatApply_eq_round_heatApply_weight hn h f (hl.trans_le ht.1) x]
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1,hDom] with y hy hh
    exact mul_nonneg (kernel_positive hn (hl.trans_le ht.1) hx hy).le (hh.1.trans hh.2)
  have hDer (t : ℝ) (ht : t ∈ Icc l (2*l)) : HasDerivAt H (HD t) t :=
    roundHeat_derivative_source hn (hl.trans_le ht.1) hx hHf
  have hNormal (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      ∀ᵐ y ∂τ, 0 ≤ normalHeatScore A t x y := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hA
    exact div_nonneg (complement_pos hn hy hA _) (kernel_positive hn (hl.trans_le ht.1) hx hy).le
  have hFInt : Integrable F τ := (h.2.2.1.integrable hf.continuous).mono
    hF.aestronglyMeasurable (hDom.mono fun y hy => by
      rw [Real.norm_of_nonneg hy.1,Real.norm_of_nonneg (hy.1.trans hy.2)]
      exact hy.2)
  have hN₀ (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      0 ≤ ∫ y, normalHeatScore A t x y*F y ∂τ :=
    integral_nonneg_of_ae ((hNormal t ht).and hDom |>.mono
      fun y hy => mul_nonneg hy.1 hy.2.1)
  have hIneq (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      (∫ y, normalHeatScore A t x y*F y ∂τ) ≤ HD t + (3/2)*(Q/l) := by
    have ht' := hl.trans_le ht.1
    have hS : ∀ᵐ y ∂τ, y ∈ sphere (0 : Amb n) (Real.sqrt (n : ℝ)) :=
      h.2.2.1.2.1.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
    have hMul {u : Amb n → ℝ} (hu : Integrable u τ) :
        Integrable (fun y => normalHeatScore A t x y*u y) τ := by
      have hInt := integrable_smul_of_continuousOn_compact_support
        (isCompact_sphere _ _) hS (normalHeatScore_continuousOn hn ht' hx h.2.1.continuous) hu
      exact hInt.congr (Eventually.of_forall fun y => by simp [smul_eq_mul,mul_comm])
    have hLe := integral_mono_ae (hMul hFInt) (hMul (h.2.2.1.integrable hf.continuous))
      ((hNormal t ht).and hDom |>.mono fun _ hy => mul_le_mul_of_nonneg_left hy.2.2 hy.1)
    have hN := integrated_normalHeatScore_le hn ht' hx h.2.2.1 h.2.1.continuous
      (h.2.2.1.integrable hf.continuous) (hDom.mono fun _ hy => hy.1.trans hy.2)
    have he : (fun r => stressHeatApply τ f r x) =ᶠ[𝓝 t] H :=
      (show ∀ᶠ r : ℝ in 𝓝 t, r ∈ Ioi 0 from Ioi_mem_nhds ht').mono
        fun _ hr => stressHeatApply_eq_round_heatApply_weight hn h f hr x
    rw [he.deriv_eq,(hDer t ht).deriv,he.eq_of_nhds,symmetric_source_Lop_eq_heat hn h hf ht' x] at hN
    have hHq : H t/(2*t) ≤ Q/(2*l) :=
      (div_le_div_of_nonneg_right (hHeat t ht) (by positivity)).trans
        (div_le_div_of_nonneg_left hQ (by positivity) (by linarith only [ht.1]))
    rw [show Q/(2*l) = (1/2)*(Q/l) by ring] at hHq
    have hCor := hCurrent t ht
    linarith only [hLe,hN,hHq,hCor]
  have hle : l ≤ 2*l := by linarith only [hl]
  have hDI : IntervalIntegrable HD volume l (2*l) :=
    ((roundHeat_fixed_point_continuousOn hn (Geometry.contDiff_lapS hHf) hx).mono
      (show Icc l (2*l) ⊆ Ici 0 from fun _ h => hl.le.trans h.1)).intervalIntegrable_of_Icc hle
  have hDual : IntervalIntegrable (fun t => HD t+(3/2)*(Q/l)) volume l (2*l) :=
    hDI.add (intervalIntegrable_const)
  have hNI : IntervalIntegrable (fun t => ∫ y, normalHeatScore A t x y*F y ∂τ) volume l (2*l) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    apply hDual.1.mono' (normalHeatScore_weighted_measurable hn h hF x hl)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc l (2*l) := ⟨ht.1.le,ht.2⟩
    rw [Real.norm_of_nonneg (hN₀ t ht')]
    exact hIneq t ht'
  have hI := intervalIntegral.integral_mono_on hle hNI hDual hIneq
  have hFTC : (∫ t in l..2*l, HD t) = H (2*l)-H l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hDI
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact hDer t ht
  rw [intervalIntegral.integral_add hDI intervalIntegrable_const,hFTC,intervalIntegral.integral_const,
    smul_eq_mul] at hI
  have ht₀ : l ∈ Icc l (2*l) := ⟨le_rfl,hle⟩
  have ht₁ : 2*l ∈ Icc l (2*l) := ⟨hle,le_rfl⟩
  have hc : (2*l-l)*((3/2)*(Q/l)) = (3/2)*Q := by field_simp; ring
  rw [hc] at hI
  linarith only [hI,hH l ht₀,hHeat (2*l) ht₁]

end YauGap.Recovery
