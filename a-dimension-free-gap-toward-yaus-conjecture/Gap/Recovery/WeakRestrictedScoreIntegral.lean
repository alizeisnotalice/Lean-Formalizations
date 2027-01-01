module

public import Gap.Recovery.CommonNormalScore
public import Gap.Moving.MovingKernelContinuity
public import Gap.Moving.MovingScoreBudget

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Moving Endpoint Metric
open scoped InnerProductSpace ContDiff Topology

variable {n : ℕ}

/-- Integrated normal score on one heat band. The two numerical inputs
are the upper heat density and the signed differentiated source of the
smooth majorant, exactly the quantities supplied by the moving weight. -/
theorem actual_weak_normalScore_band (hn : 0 < n)
    {ρ f F : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hf : MemLp f 2 (weighted ρ)) (hF : Integrable F (weighted ρ))
    (hDom : ∀ᵐ y ∂weighted ρ, 0 ≤ F y ∧ F y ≤ f y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) {l Q B : ℝ} (hl : 0 < l) (hQ : 0 ≤ Q)
    (hHeat : ∀ t ∈ Icc l (2*l), stressHeatApply (weighted ρ) f t x ≤ Q)
    (hCurrent : ∀ t ∈ Icc l (2*l),
      (∫ y,Lop A (kernel n t x) y*f y ∂weighted ρ) ≤ B/l) :
    (∫ t in l..2*l, ∫ y, normalHeatScore A t x y*F y ∂weighted ρ) ≤ (3/2)*Q+B := by
  let τ := weighted ρ
  let H := fun t => stressHeatApply τ f t x
  let D := fun t => ∫ y,series n 1 0 t (coord x y)*f y ∂τ
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hfi := hf.integrable (by norm_num)
  have hH (t : ℝ) (ht : t ∈ Icc l (2*l)) : 0 ≤ H t :=
    stressHeatApply_nonneg hn (hl.trans_le ht.1) hx h.2.2.1.2.1 (hDom.mono fun _ hy => hy.1.trans hy.2)
  have hDer (t : ℝ) (ht : t ∈ Icc l (2*l)) : HasDerivAt H (D t) t := by
    have ht' := hl.trans_le ht.1
    have he := heat_integral_hasDerivAt hn ht' hx h.2.2.1.2.1 hfi
    apply he.congr_deriv
    apply integral_congr_ae
    filter_upwards [h.2.2.1.2.1] with y hy
    rw [(kernel_heat hn hx hy ht').unique (series_deriv_t hn 0 0 ht' (coord x y))]
  have hNormal (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      ∀ᵐ y ∂τ, 0 ≤ normalHeatScore A t x y := by
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hA
    exact div_nonneg (complement_pos hn hy hA _) (kernel_positive hn (hl.trans_le ht.1) hx hy).le
  have hN₀ (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      0 ≤ ∫ y, normalHeatScore A t x y*F y ∂τ :=
    integral_nonneg_of_ae ((hNormal t ht).and hDom |>.mono
      fun y hy => mul_nonneg hy.1 hy.2.1)
  have hIneq (t : ℝ) (ht : t ∈ Icc l (2*l)) :
      (∫ y, normalHeatScore A t x y*F y ∂τ) ≤ D t+(Q/2+B)/l := by
    have ht' := hl.trans_le ht.1
    have hS : ∀ᵐ y ∂τ, y ∈ sphere (0 : Amb n) (Real.sqrt (n : ℝ)) :=
      h.2.2.1.2.1.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
    have hMul {u : Amb n → ℝ} (hu : Integrable u τ) :
        Integrable (fun y => normalHeatScore A t x y*u y) τ := by
      have hInt := integrable_smul_of_continuousOn_compact_support
        (isCompact_sphere _ _) hS (normalHeatScore_continuousOn hn ht' hx h.2.1.continuous) hu
      exact hInt.congr (Eventually.of_forall fun y => by simp [smul_eq_mul,mul_comm])
    have hLe := integral_mono_ae (hMul hF) (hMul hfi)
      ((hNormal t ht).and hDom |>.mono fun _ hy => mul_le_mul_of_nonneg_left hy.2.2 hy.1)
    have hN := integrated_normalHeatScore_le hn ht' hx h.2.2.1 h.2.1.continuous
      hfi (hDom.mono fun _ hy => hy.1.trans hy.2)
    rw [(hDer t ht).deriv] at hN
    have hHq : H t/(2*t) ≤ Q/(2*l) :=
      (div_le_div_of_nonneg_right (hHeat t ht) (by positivity)).trans
        (div_le_div_of_nonneg_left hQ (by positivity) (by linarith only [ht.1]))
    rw [show Q/(2*l) = (1/2)*(Q/l) by ring] at hHq
    have hCor := hCurrent t ht
    change _ ≤ D t + (∫ y,Lop A (kernel n t x) y*f y ∂τ)+H t/(2*t) at hN
    rw [add_div,show Q/2/l = (1/2)*(Q/l) by ring]
    linarith only [hLe,hN,hHq,hCor]
  have hle : l ≤ 2*l := by linarith only [hl]
  have hDI : IntervalIntegrable D volume l (2*l) := by
    let S := sphere (0 : Amb n) (Real.sqrt n)
    let J (t : ℝ) (y : Amb n) := series n 1 0 (max l t) (coord x y)
    let f₂ := hf.toLp f
    have hS : ∀ᵐ y ∂τ,y ∈ S := h.2.2.1.2.1.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
    have hJ : Continuous (Function.uncurry J) :=
      eval_series_continuous hn 1 hl continuous_fst ((coord_smooth x).continuous.comp continuous_snd)
    have hC := continuousOn_moving_kernel_pairing (isCompact_sphere (0 : Amb n) (Real.sqrt n))
      hS (isClosed_Icc (a := l) (b := 2*l)) hJ.continuousOn
      (g := fun _ => f₂) continuousOn_const
    apply (hC.congr (g := D) ?_).intervalIntegrable_of_Icc hle
    intro t ht
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with y hy
    change series n 1 0 t (coord x y)*f y = f₂ y • J t y
    rw [hy,smul_eq_mul,show J t y = series n 1 0 t (coord x y) by unfold J; rw [max_eq_right ht.1],mul_comm]
  have hDual : IntervalIntegrable (fun t => D t+(Q/2+B)/l) volume l (2*l) :=
    hDI.add intervalIntegrable_const
  have hNI : IntervalIntegrable (fun t => ∫ y, normalHeatScore A t x y*F y ∂τ) volume l (2*l) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    let F₀ := hF.aestronglyMeasurable.mk F
    have hFM : Measurable F₀ := hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hNM := normalHeatScore_weighted_measurable hn h hFM x (b := 2*l) hl
    have hNM' : AEStronglyMeasurable (fun t => ∫ y, normalHeatScore A t x y*F y ∂τ)
        (volume.restrict (Ioc l (2*l))) := by
      apply hNM.congr
      exact ae_of_all _ fun t => integral_congr_ae (hF.aestronglyMeasurable.ae_eq_mk.symm.mono
        fun y hy => congrArg (normalHeatScore A t x y * ·) hy)
    apply hDual.1.mono' hNM'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ Icc l (2*l) := ⟨ht.1.le,ht.2⟩
    rw [Real.norm_of_nonneg (hN₀ t ht')]
    exact hIneq t ht'
  have hI := intervalIntegral.integral_mono_on hle hNI hDual hIneq
  have hFTC : (∫ t in l..2*l, D t) = H (2*l)-H l := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hDI
    intro t ht
    rw [uIcc_of_le hle] at ht
    exact hDer t ht
  rw [intervalIntegral.integral_add hDI intervalIntegrable_const,hFTC,intervalIntegral.integral_const,
    smul_eq_mul] at hI
  have ht₀ : l ∈ Icc l (2*l) := ⟨le_rfl,hle⟩
  have ht₁ : 2*l ∈ Icc l (2*l) := ⟨hle,le_rfl⟩
  have hc : (2*l-l)*((Q/2+B)/l) = Q/2+B := by field_simp; ring
  rw [hc] at hI
  linarith only [hI,hH l ht₀,hHeat (2*l) ht₁]

end YauGap.Recovery
