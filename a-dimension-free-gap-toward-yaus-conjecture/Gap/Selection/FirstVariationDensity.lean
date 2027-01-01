module

public import Gap.Selection.FirstVariationHeat
public import Gap.Core.Replacement.Data
public import Gap.Geometry.HeatTraceTimeContinuity

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Heat YauGap.Recovery YauGap.Moving InnerProductSpace

variable {n : ℕ} {σ : Measure (Amb n)}

/-- The actual heated density of a finite round measure. -/
def firstVariationDensity (σ : Measure (Amb n)) (t : ℝ) (x : Amb n) :=
  ∫ y, kernel n t x y ∂σ

theorem firstVariationDensity_smooth [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (firstVariationDensity σ t) :=
  (finite_round_param hσ).smooth_integral (kernel_smooth hn ht)

theorem firstVariationDensity_duality [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {φ : Amb n → ℝ} (hφ : Continuous φ) :
    (∫ x, φ x*firstVariationDensity σ t x ∂round n) =
      ∫ y, heatApply (kernel n) t φ y ∂σ := by
  let H (p : Amb n × Amb n) := φ p.1 * kernel n t p.1 p.2
  have hH : Continuous H := (hφ.comp continuous_fst).mul (kernel_smooth hn ht).continuous
  have hi := ((Smoothing.round_param n).prod (finite_round_param hσ)).integrable hH
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂σ ∂round n := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => (integral_const_mul _ _).symm
    _ = ∫ y, ∫ x, H (x,y) ∂round n ∂σ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        rw [heatApply, ite_eq_right ht.ne']
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change φ x * kernel n t x y = kernel n t y x * φ x
          rw [kernel_symm t x y,mul_comm]

theorem firstVariationDensity_mass [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) :
    (∫ x, firstVariationDensity σ t x ∂round n) = σ.real univ := by
  have h := firstVariationDensity_duality hn hσ ht (φ := fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at h
  rw [h]
  calc
    _ = ∫ _ : Amb n, (1 : ℝ) ∂σ := by
      apply integral_congr_ae
      filter_upwards [hσ] with x hx
      rw [heatApply,ite_eq_right ht.ne']
      simp only [mul_one]
      exact kernel_mass hn ht hx
    _ = _ := by simp

theorem firstVariationDensity_positive [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) (hMass : 0 < σ.real univ)
    {t : ℝ} (ht : 0 < t) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 < firstVariationDensity σ t x := by
  let k := kernel n t x
  have hPos : ∀ᵐ y ∂σ, 0 < k y :=
    hσ.mono fun y hy => kernel_positive hn ht hx hy
  have hSupport : ∀ᵐ y ∂σ, y ∈ Function.support k :=
    hPos.mono fun y hy => hy.ne'
  have hk : Integrable k σ := (finite_round_param hσ).integrable (kernel_slice hn ht x).continuous
  have hM : σ (Function.support k) = σ univ := by
    rw [← Measure.restrict_apply_univ,Measure.restrict_eq_self_of_ae_mem hSupport]
  change 0 < ∫ y, k y ∂σ
  rw [integral_pos_iff_support_of_nonneg_ae (hPos.mono fun _ hy => hy.le) hk,hM]
  exact (ENNReal.toReal_pos_iff.mp hMass).1

theorem firstVariationDensity_weak_zero [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n)
    {φ : Amb n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Tendsto (fun t => ∫ x, φ x*firstVariationDensity σ t x ∂round n)
      (𝓝[>] 0) (𝓝 (∫ x, φ x ∂σ)) := by
  let hK := actual_heat_kernel hn
  have hP := hK.2.2.2 φ hφ
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hEq : (fun t => ∫ x, φ x*firstVariationDensity σ t x ∂round n)
      =ᶠ[𝓝[>] (0 : ℝ)] fun t => ∫ x, heatApply (kernel n) t φ x ∂σ :=
    hTime.mono fun t ht => firstVariationDensity_duality hn hσ ht hφ.continuous
  apply Tendsto.congr' hEq.symm
  obtain ⟨M,hM⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  have hBound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |φ x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact hM x (mem_sphere_zero_iff_norm.mpr hx)
  refine tendsto_integral_filter_of_dominated_convergence (fun x : Amb n => M) ?_ ?_
    (integrable_const M) ?_
  · exact hTime.mono fun t ht => (hP.2.1 t ht).continuous.aestronglyMeasurable
  · exact hTime.mono fun t ht => hσ.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact round_heatKernel_apply_abs_le hK hφ.continuous M hBound ht.le hx
  · apply hσ.mono
    intro x hx
    have hMaps : MapsTo (fun r : ℝ => (r,x)) (Ici (0 : ℝ))
        (Ici (0 : ℝ) ×ˢ {z : Amb n | ‖z‖ = Real.sqrt n}) := fun r hr => ⟨hr,hx⟩
    have hc := hP.1.comp (continuous_id.continuousOn.prodMk continuousOn_const) hMaps 0
      (mem_Ici.mpr le_rfl)
    have h0 : heatApply (kernel n) 0 φ x = φ x := by simp [heatApply]
    change Tendsto (fun t => heatApply (kernel n) t φ x) (𝓝[Ici (0 : ℝ)] 0)
      (𝓝 (heatApply (kernel n) 0 φ x)) at hc
    rw [h0] at hc
    exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem finite_actual_heat_joint [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) (a : ℕ) :
    Replacement.PositiveJoint (Heat.flow a σ (fun _ => 1)) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  let G (q : ℝ × Amb n) (y : Amb n) := Heat.series n a 0 (max (p.1/2) q.1) (Heat.coord q.2 y)
  have hG : Continuous (Function.uncurry G) := Heat.eval_series_continuous hn a (half_pos ht)
    continuous_fst.fst ((coord_pair_smooth n).continuous.comp (continuous_fst.snd.prodMk continuous_snd))
  have hc := (finite_round_param hσ).continuous_integral hG
  apply ContinuousAt.continuousWithinAt
  apply (hc.continuousAt (x := p)).congr
  have hgt : ∀ᶠ q : ℝ × Amb n in 𝓝 p, p.1/2 < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds (half_lt_self ht))
  filter_upwards [hgt] with q hq
  simp only [G,max_eq_right hq.le,Heat.flow,mul_one]

/-- Differentiate the smoothed density in space for the original finite
measure, including when the measure is singular. -/
theorem finite_round_grad_heat_density [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t) (x : Amb n) :
    gradS (fun r => ∫ y, Heat.kernel n t r y ∂σ) x =
      ∫ y, gradS (fun r => Heat.kernel n t r y) x ∂σ := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let k := Heat.kernel n t
  let w : Amb n → ℝ := fun _ => 1
  have hw : Integrable w σ := integrable_const 1
  have hSupport : ∀ᵐ y ∂σ, y ∈ S := hσ.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
  have hK : ContDiffOn ℝ 1 (Function.uncurry k) (univ ×ˢ S) :=
    ((kernel_smooth hn ht).of_le (by simp)).contDiffOn
  have hD := hasFDerivAt_weighted_integral_compact_support σ
    (isCompact_sphere (0 : Amb n) _) hSupport isOpen_univ hK hw (mem_univ x)
  let L : (Amb n →L[ℝ] ℝ) →L[ℝ] Amb n :=
    (proj x).comp (toDual ℝ (Amb n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := fun y => fderiv ℝ (fun r => k r y) x
  have hDAll : ContinuousOn (Function.uncurry (fun r y => fderiv ℝ (fun r' => k r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hDC : ContinuousOn D S := hDAll.uncurry_left x (mem_univ x)
  have hI := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
      hSupport hDC hw
  have he : (fun r => ∫ y, w y • k r y ∂σ) = fun r => ∫ y, k r y ∂σ := by
    funext r
    change (∫ y, (1 : ℝ) • k r y ∂σ) = _
    simp only [one_smul]
  unfold gradS
  rw [gradient, ← he, hD.fderiv]
  change L (∫ y, w y • D y ∂σ) = ∫ y, L (D y) ∂σ
  rw [← L.integral_comp_comm hI]
  simp only [w, one_smul]

theorem finite_round_lap_heat_density [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    lapS (firstVariationDensity σ t) x = Heat.flow 1 σ (fun _ => 1) t x := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let k := Heat.kernel n t
  let w : Amb n → ℝ := fun _ => 1
  have hw : Integrable w σ := integrable_const 1
  have hk : ContDiff ℝ ∞ (Function.uncurry k) := kernel_smooth hn ht
  have hSupport : ∀ᵐ y ∂σ, y ∈ S := hσ.mono fun y hy => mem_sphere_zero_iff_norm.mpr hy
  let KGrad := fun r y => roundGradKernel k (r,y)
  have hK : ContDiffOn ℝ 1 (Function.uncurry KGrad) (univ ×ˢ S) :=
    ((roundGradKernel_contDiff hk).of_le (by simp)).contDiffOn
  have hD := hasFDerivAt_weighted_integral_compact_support σ
    (isCompact_sphere (0 : Amb n) _) hSupport isOpen_univ hK hw (mem_univ x)
  let D := fun y => fderiv ℝ (fun r => KGrad r y) x
  have hDAll : ContinuousOn (Function.uncurry (fun r y => fderiv ℝ (fun r' => KGrad r' y) r))
      (univ ×ˢ S) := (hK.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hDC : ContinuousOn D S := hDAll.uncurry_left x (mem_univ x)
  have hI := integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _)
      hSupport hDC hw
  change roundLapPost x (fderiv ℝ (gradS (fun r => ∫ y, k r y ∂σ)) x) = _
  rw [funext (finite_round_grad_heat_density hn hσ ht)]
  have he : (fun r => ∫ y, KGrad r y ∂σ) = fun r => ∫ y, w y • KGrad r y ∂σ := by
    funext r
    simp only [w,one_smul]
  change roundLapPost x (fderiv ℝ (fun r => ∫ y, KGrad r y ∂σ) x) = _
  rw [he,hD.fderiv,← (roundLapPost x).integral_comp_comm hI]
  unfold Heat.flow
  apply integral_congr_ae
  filter_upwards [hσ] with y hy
  simp only [map_smul, w, one_smul, mul_one]
  change lapS (fun r => k r y) x = Heat.series n 1 0 t (Heat.coord x y)
  rw [show (fun r => k r y) = k y from funext fun r => kernel_symm t r y]
  have hs := Heat.series_deriv_t hn 0 0 ht (Heat.coord y x)
  change HasDerivAt (fun v => Heat.kernel n v y x) (Heat.series n 1 0 t (Heat.coord y x)) t at hs
  exact ((kernel_heat hn hy hx ht).unique hs).trans (by rw [coord_comm y x])

theorem firstVariationDensity_joint [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) : Replacement.PositiveJoint (firstVariationDensity σ) := by
  have he : firstVariationDensity σ = Heat.flow 0 σ (fun _ => 1) := by
    funext t x
    unfold firstVariationDensity Heat.flow
    simp only [mul_one]
    rfl
  rw [he]
  exact finite_actual_heat_joint hn hσ 0

theorem firstVariationDensity_lap_joint [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) :
    Replacement.PositiveJoint (fun t => lapS (firstVariationDensity σ t)) := by
  apply (finite_actual_heat_joint hn hσ 1).congr
  intro p hp
  exact finite_round_lap_heat_density hn hσ hp.1 hp.2

theorem firstVariationDensity_heat [IsFiniteMeasure σ] (hn : 0 < n)
    (hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n) {t : ℝ} (ht : 0 < t)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (fun r => firstVariationDensity σ r x) (lapS (firstVariationDensity σ t) x) t := by
  rw [finite_round_lap_heat_density hn hσ ht hx]
  have he : (fun r => firstVariationDensity σ r x) = fun r => Heat.flow 0 σ (fun _ => 1) r x := by
    funext r
    unfold firstVariationDensity Heat.flow
    simp only [mul_one]
    rfl
  rw [he]
  exact finite_actual_heat_flow_deriv hn hσ continuous_const ht hx

end YauGap.Selection
