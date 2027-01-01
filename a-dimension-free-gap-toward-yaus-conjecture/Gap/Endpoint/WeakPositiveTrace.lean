module

public import Gap.Endpoint.PositivePrimitiveAlgebra
public import Gap.Recovery.SingleTimeTrace

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Heat
open scoped ContDiff ENNReal Topology

/-- The actual positive trace estimate extends to nonnegative L¹
sources with a finite genuine heat primitive. This is needed for
squared weak derivatives and absolute weak Laplacians. -/
theorem round_positive_trace_integrable {n : ℕ} (hn : 0 < n)
    {F Y : Amb n → ℝ} (hF : Integrable F (round n)) (hF₀ : ∀ᵐ y ∂round n, 0 ≤ F y)
    (hY : ContDiff ℝ ∞ Y) {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hHeat : ∀ᵐ x ∂round n, positiveHeatPrimitive n t F x ≤ ENNReal.ofReal B) :
    (∫ y, F y*Y y^2 ∂round n) ≤ B/(1-Real.exp (-1)) *
      ∫ y, t⁻¹*Y y^2+‖gradS Y y‖^2 ∂round n := by
  let μ := round n
  let R := B/(1-Real.exp (-1)) * ∫ y, t⁻¹*Y y^2+‖gradS Y y‖^2 ∂μ
  let C (j : ℕ) : ℝ := j+1
  let f (j : ℕ) (y : Amb n) : ℝ := min (max (F y) 0) (C j)
  have hC (j : ℕ) : 0 ≤ C j := by unfold C; positivity
  have hFm (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    ((continuous_id.max continuous_const).min continuous_const).comp_aestronglyMeasurable hF.aestronglyMeasurable
  have hFb (j : ℕ) (y : Amb n) : 0 ≤ f j y ∧ f j y ≤ C j :=
    ⟨le_min (le_max_right _ _) (hC j),min_le_right _ _⟩
  have hP (j : ℕ) : MemLp (f j) 2 μ := MemLp.of_bound (hFm j) _ (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (hFb j y).1]; exact (hFb j y).2)
  let fL (j : ℕ) := (hP j).toLp (f j)
  have hFirst (j : ℕ) : ∀ᵐ x ∂μ, (∫ r in 0..t, heatApply (kernel n) r (fL j) x) ≤ B := by
    filter_upwards [hHeat,round_support n] with x hxHeat hx
    let g r := heatApply (kernel n) r (fL j) x
    have hi := (Lp.memLp (fL j)).integrable (by norm_num)
    have hg : ∀ᵐ y ∂μ, 0 ≤ fL j y ∧ fL j y ≤ C j := by
      filter_upwards [(hP j).coeFn_toLp] with y hy
      exact hy ▸ hFb j y
    have hge : ∀ᵐ r ∂volume.restrict (Ioc 0 t), 0 ≤ g r :=
      (ae_restrict_mem measurableSet_Ioc).mono fun r hr =>
        round_heat_apply_nonnegative_ae hn hr.1 hx (hg.mono fun _ hy => hy.1)
    have hgB : ∀ᵐ r ∂volume.restrict (Ioc 0 t), ‖g r‖ ≤ C j := by
      filter_upwards [hge,ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc 0 t))] with r hr₀ hr
      rw [Real.norm_of_nonneg hr₀]
      exact (round_heat_apply_mono_ae hn hr.1 hx hi (integrable_const _) (hg.mono fun _ hy => hy.2)).trans_eq
        (round_heat_apply_const hn hr.1.le hx (C j))
    have hMeas : AEStronglyMeasurable g (volume.restrict (Ioc 0 t)) := by
      apply AEMeasurable.aestronglyMeasurable
      apply (round_heat_apply_continuousOn_pos hn hi hx).aemeasurable
        measurableSet_Ioi |>.mono_measure
      exact Measure.restrict_mono (show Ioc 0 t ⊆ Ioi 0 from fun _ hr => hr.1) le_rfl
    have hint : IntegrableOn g (Ioc 0 t) := by
      let : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
      exact Integrable.of_bound hMeas (C j) hgB
    have hDom : fL j ≤ᵐ[μ] F := by
      filter_upwards [(hP j).coeFn_toLp,hF₀] with y hy hfy
      change fL j y ≤ F y
      rw [hy]
      exact (min_le_left _ _).trans_eq (max_eq_left hfy)
    have hp := (positiveHeatPrimitive_mono_source hn hx hi hF hDom).trans hxHeat
    change (∫⁻ r in Ioc 0 t, ENNReal.ofReal (g r)) ≤ ENNReal.ofReal B at hp
    rw [← ofReal_integral_eq_lintegral_ofReal hint hge] at hp
    rw [intervalIntegral.integral_of_le ht.le]
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hp
  have hEach (j : ℕ) : (∫ y, f j y*Y y^2 ∂μ) ≤ R := by
    have hb : ∀ᵐ y ∂μ, 0 ≤ fL j y ∧ fL j y ≤ C j := by
      filter_upwards [(hP j).coeFn_toLp] with y hy
      exact hy ▸ hFb j y
    have hh := actual_round_positive_trace hn (fL j) hY (hC j) ht hB hb (hFirst j)
    have he : (∫ y, fL j y*Y y^2 ∂μ) = ∫ y, f j y*Y y^2 ∂μ :=
      integral_congr_ae ((hP j).coeFn_toLp.mono fun y hy => by
        change ((hP j).toLp (f j)) y*Y y^2 = f j y*Y y^2
        rw [hy])
    rwa [he] at hh
  obtain ⟨D,hD⟩ := norm_ae_bounded_round (round_support n) (hY.continuous.pow 2).continuousOn
  have hLimit : Tendsto (fun j => ∫ y, f j y*Y y^2 ∂μ) atTop (𝓝 (∫ y, F y*Y y^2 ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun y => ‖F y‖*D)
    · exact fun j => (hFm j).mul (hY.continuous.pow 2).aestronglyMeasurable
    · exact hF.norm.mul_const _
    · intro j
      filter_upwards [hF₀,hD] with y hy hyD
      have hf : 0 ≤ f j y := (hFb j y).1
      have hFy : f j y ≤ F y := (min_le_left _ _).trans_eq (max_eq_left hy)
      rw [norm_mul,Real.norm_of_nonneg hf,Real.norm_of_nonneg hy]
      exact mul_le_mul hFy hyD (norm_nonneg _) hy
    · filter_upwards [hF₀] with y hy
      have hCtop : Tendsto C atTop atTop := by
        exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
      have he : (fun j => f j y*Y y^2) =ᶠ[atTop] (fun _ => F y*Y y^2) :=
        (hCtop.eventually_ge_atTop (F y)).mono fun j hj => by
          change min (max (F y) 0) (C j)*Y y^2 = _
          rw [max_eq_left hy,min_eq_left hj]
      exact (tendsto_congr' he).mpr tendsto_const_nhds
  exact le_of_tendsto hLimit (Eventually.of_forall hEach)

end YauGap.Endpoint
