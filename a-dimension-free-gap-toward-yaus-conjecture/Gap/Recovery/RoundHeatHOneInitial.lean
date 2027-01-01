module

public import Gap.Recovery.RoundHeatHOneConvergence
public import Gap.Recovery.VectorHeatAdjoint

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter InnerProductSpace Geometry Selection Heat Moving
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem round_heat_grad_initial_smooth (hn : 0 < n)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
    Tendsto (fun t => ∫ x, ‖gradS (heatApply (kernel n) t g) x-gradS g x‖^2 ∂round n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let Y := gradS g
  let Q := fun p : ℝ × Amb n => vectorRotationHeat hn (Real.toNNReal p.1) Y p.2
  have hQ : Continuous Q := vectorRotationHeat_joint_continuous hn (contDiff_gradS hg).continuous
  have hY : Continuous Y := (contDiff_gradS hg).continuous
  let G := fun p : ℝ × Amb n => ‖Q p-Y p.2‖^2
  have hG : Continuous G := (hQ.sub (hY.comp continuous_snd)).norm.pow 2
  have hC := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_sphere (0:Amb n) (Real.sqrt n))
  obtain ⟨B,hB⟩ := hC.exists_bound_of_continuousOn hG.continuousOn
  have hZ : ∀ x, G (0,x) = 0 := by
    intro x
    simp [G,Q,vectorRotationHeat_zero hn]
  have hLim : Tendsto (fun t => ∫ x,G (t,x) ∂round n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hT : Tendsto (fun t => ∫ x,G (t,x) ∂round n) (𝓝[>] (0:ℝ))
        (𝓝 (∫ x,G (0,x) ∂round n)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      · exact Eventually.of_forall fun t =>
          (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin,hlt] with t (ht : 0 < t) ht'
        exact (round_support n).mono fun x hx =>
          hB (t,x) ⟨⟨ht.le,ht'.le⟩,mem_sphere_zero_iff_norm.mpr hx⟩
      · exact integrable_const _
      · apply ae_of_all
        intro x
        exact ((hG.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousAt (x := 0)).continuousWithinAt
    simpa only [hZ,integral_zero] using hT
  apply hLim.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  apply integral_congr_ae
  filter_upwards [round_support n] with x hx
  unfold G Q
  rw [← gradS_rotationHeat hn _ hg,gradS_scalarRotationHeat_eq_heatApply hn ht hg hx]

/-- Strong convergence of positive-time regularization in the full
gradient jet of the closed physical volume H¹ space. -/
theorem round_heat_grad_initial (hn : 0 < n) {f : Amb n → ℝ} {df : Amb n → Amb n}
    (h : VolumeHOne f df) :
    Tendsto (fun t => ∫ x, ‖gradS (heatApply (kernel n) t f) x-df x‖^2 ∂round n)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let μ := round n
  let P := heatApply (kernel n)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hJet := h
  obtain ⟨hF,hD,F,hS,_,hGrad⟩ := h
  have hSmall := hGrad.eventually_lt_const (show 0 < ε/12 by positivity)
  obtain ⟨j,hj⟩ := hSmall.exists
  let g := F j
  let dg := gradS g
  have hg : ContDiff ℝ ∞ g := hS j
  have hDiff := round_heat_grad_initial_smooth hn hg
  have hTime := hDiff.eventually_lt_const (show 0 < ε/6 by positivity)
  filter_upwards [self_mem_nhdsWithin,hTime] with t (ht : 0 < t) htSmall
  have hA := round_heat_gradient_distance hn ht hJet hg
  have hPf := round_heatApply_smooth_integrable hn ht (hF.integrable (by norm_num))
  have hPg := (heat_solves hn hg).2.1 t ht
  have hPf₂ : MemLp (gradS (P t f)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hPf).continuous
  have hPg₂ : MemLp (gradS (P t g)) 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hPg).continuous
  have hG₂ : MemLp dg 2 μ := memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous
  let A := fun x => gradS (P t f) x-gradS (P t g) x
  let B := fun x => gradS (P t g) x-dg x
  let D := fun x => dg x-df x
  have hAi : Integrable (fun x => ‖A x‖^2) μ := (hPf₂.sub hPg₂).integrable_norm_pow (by norm_num)
  have hBi : Integrable (fun x => ‖B x‖^2) μ := (hPg₂.sub hG₂).integrable_norm_pow (by norm_num)
  have hDi : Integrable (fun x => ‖D x‖^2) μ := (hG₂.sub hD).integrable_norm_pow (by norm_num)
  have hEq : ∀ x, gradS (P t f) x-df x = A x+B x+D x := by
    intro x
    dsimp [A,B,D]
    abel
  have hTri (x : Amb n) :
      ‖gradS (P t f) x-df x‖^2 ≤ 3*(‖A x‖^2+‖B x‖^2+‖D x‖^2) := by
    rw [hEq]
    have hh : ‖A x+B x+D x‖ ≤ ‖A x‖+‖B x‖+‖D x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hh 2
    nlinarith only [hs,sq_nonneg (‖A x‖-‖B x‖),sq_nonneg (‖B x‖-‖D x‖),sq_nonneg (‖A x‖-‖D x‖)]
  have hInt := integral_mono ((hPf₂.sub hD).integrable_norm_pow (by norm_num))
    (((hAi.add hBi).add hDi).const_mul 3) hTri
  change _ ≤ (∫ x,3*(‖A x‖^2+‖B x‖^2+‖D x‖^2) ∂μ) at hInt
  rw [integral_const_mul] at hInt
  have hSum : (∫ x,‖A x‖^2+‖B x‖^2+‖D x‖^2 ∂μ) =
      (∫ x,‖A x‖^2 ∂μ)+(∫ x,‖B x‖^2 ∂μ)+(∫ x,‖D x‖^2 ∂μ) := by
    have hOne : Integrable (fun x => ‖A x‖^2+‖B x‖^2) μ := hAi.add hBi
    have hTwo : (∫ x, (‖A x‖^2+‖B x‖^2)+‖D x‖^2 ∂μ) =
        (∫ x, ‖A x‖^2+‖B x‖^2 ∂μ)+(∫ x, ‖D x‖^2 ∂μ) := integral_add hOne hDi
    exact hTwo.trans (congrArg (· + (∫ x, ‖D x‖^2 ∂μ)) (integral_add hAi hBi))
  rw [hSum] at hInt
  change (∫ x, ‖gradS (P t f) x-df x‖^2 ∂μ) ≤ _ at hInt
  have hJ : (∫ x, ‖D x‖^2 ∂μ) < ε/12 := hj
  have hb : (∫ x, ‖B x‖^2 ∂μ) < ε/6 := htSmall
  have ha : (∫ x, ‖A x‖^2 ∂μ) ≤ (∫ x, ‖D x‖^2 ∂μ) := by
    have he : (∫ x, ‖df x-gradS g x‖^2 ∂μ) = ∫ x, ‖D x‖^2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun x => by
        change ‖df x-gradS g x‖^2 = ‖gradS g x-df x‖^2
        rw [norm_sub_rev])
    exact hA.trans_eq he
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith only [hInt,hJ,hb,ha,hε]

end YauGap.Recovery
