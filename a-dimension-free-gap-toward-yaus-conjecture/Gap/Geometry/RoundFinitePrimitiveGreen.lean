module

public import Gap.Geometry.RoundL2Laplacian
public import Gap.Core.Components.Kernel
public import Gap.Recovery.RoundHeatRough
public import Gap.Recovery.DisplacementNear

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Transport YauGap.Heat YauGap.Limit
open scoped ContDiff Topology InnerProductSpace ENNReal Interval

namespace YauGap.Geometry

variable {n : ℕ}

theorem round_heat_borel_trajectory {g : ℝ → Amb n → ℝ} (hg : Measurable (uncurry g))
    {v : ℝ → ℝ} (hv : Measurable v) :
    Measurable (fun q : ℝ×Amb n => heatApply (kernel n) (v q.1) (g q.1) q.2) := by
  have hk : Measurable (fun q : (ℝ×Amb n)×Amb n => kernel n (v q.1.1) q.1.2 q.2) :=
    Transfer.kernel_measurable (hv.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  have h : Measurable (fun q : ℝ×Amb n => ∫ y,kernel n (v q.1) q.2 y*g q.1 y ∂round n) :=
    ((hk.mul (hg.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'
    (ν := round n)).measurable
  let Z : Set (ℝ×Amb n) := {q | v q.1 = 0}
  have hZ : MeasurableSet Z := (hv.comp measurable_fst) (measurableSet_singleton 0)
  simpa only [heatApply,Function.uncurry,show ∀ q : ℝ×Amb n, q ∈ Z ↔ v q.1 = 0 from fun _ => Iff.rfl] using hg.ite hZ h

theorem round_heat_borel_congr {f g : Amb n → ℝ} (hf : f =ᵐ[round n] g) {l : ℝ}
    (hl : 0 < l) (x : Amb n) : heatApply (kernel n) l f x = heatApply (kernel n) l g x := by
  simp only [heatApply,ite_eq_right hl.ne']
  exact integral_congr_ae (hf.mono (fun y hy => congrArg (kernel n l x y * ·) hy))

private theorem round_primitive_l2_weak (hn : 0 < n) (F : Lp ℝ 2 (round n))
    (f : SmoothSphereTests n) {u : ℝ} (hu : 0 < u) :
    let z := smoothRoundH2 (round n) (round_support n) f.val f.property
    let P t := roundHeatOperator (actual_heat_kernel hn) t F
    (∫ l in Ioo 0 u,⟪roundH2D n z,P l⟫_ℝ) =
      ⟪roundH2Value z,F⟫_ℝ-⟪roundH2Value z,P u⟫_ℝ := by
  intro z P
  have hP : ContinuousOn P (Ici 0) := roundHeatOperator_continuousOn hn (actual_heat_kernel hn) F
  let φ t := ⟪roundH2Value z,P t⟫_ℝ
  have hφ : ContinuousOn φ (Icc 0 u) :=
    (continuous_const.inner continuous_id).comp_continuousOn (hP.mono Icc_subset_Ici_self)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 u) :
      HasDerivAt φ (-⟪roundH2D n z,P t⟫_ℝ) t :=
    roundHeatOperator_weakDerivative_of_Lp hn (actual_heat_kernel hn) (joint_laplacian hn) F f ht.1
  have hC : ContinuousOn (fun t => ⟪roundH2D n z,P t⟫_ℝ) (Icc 0 u) :=
    (continuous_const.inner continuous_id).comp_continuousOn (hP.mono Icc_subset_Ici_self)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.le hφ hDeriv
    (hC.neg.intervalIntegrable_of_Icc hu.le)
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le hu.le,integral_Ioc_eq_integral_Ioo] at hFTC
  have hZero : P 0 = F := by simp [P,roundHeatOperator]
  unfold φ at hFTC
  rw [hZero] at hFTC
  linarith only [hFTC]

set_option maxHeartbeats 2200000 in
/-- For a bounded Borel charge the finite physical heat primitive has
weak negative Laplacian equal to the charge minus its terminal heat. -/
theorem round_primitive_borel_green (hn : 0 < n) {g : Amb n → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ x, ‖x‖ = Real.sqrt n → |g x| ≤ C)
    (f : SmoothSphereTests n) {u : ℝ} (hu : 0 < u) :
    (∫ x,Transport.integrateHeat u (round n) g x*(-lapS f.val x) ∂round n) =
      ∫ x,(g x-heatApply (kernel n) u g x)*f.val x ∂round n := by
  let μ := round n
  let ν := volume.restrict (Ioo 0 u)
  let z := smoothRoundH2 μ (round_support n) f.val f.property
  let D x := -lapS f.val x
  let Q l := heatApply (kernel n) l g
  have hQ : Measurable (Function.uncurry Q) :=
    round_heat_borel_trajectory (g := fun _ => g) (hg.comp measurable_snd) measurable_id
  let hG := bounded_round_measurable_toLp hg hB
  let F := hG.toLp g
  have hFe : F =ᵐ[μ] g := hG.coeFn_toLp
  have hQb (l : ℝ) (hl : 0 < l) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |Q l x| ≤ C := by
    change |heatApply (kernel n) l g x| ≤ C
    rw [← round_heat_borel_congr hFe hl x]
    apply round_heatKernel_apply_abs_le_ae (actual_heat_kernel hn) F C _ hl hx
    filter_upwards [round_support n,hFe] with y hy he
    rw [he]
    exact hB y hy
  have hQe (l : ℝ) (hl : 0 < l) : roundHeatOperator (actual_heat_kernel hn) l F =ᵐ[μ] Q l := by
    rw [roundHeatOperator, dite_eq_left hl]
    exact (roundHeatL2_ae (actual_heat_kernel hn) hl F).trans
      (ae_of_all _ fun x => round_heat_borel_congr hFe hl x)
  have hD : Continuous D := (contDiff_lapS f.property).continuous.neg
  obtain ⟨B,hDB⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hD.continuousOn
  let H (q : Amb n×ℝ) := Q q.2 q.1*D q.1
  have hH : Measurable H := (hQ.comp measurable_swap).mul (hD.measurable.comp measurable_fst)
  let : IsFiniteMeasure ν := ⟨by rw [show ν univ = volume (Ioo 0 u) from Measure.restrict_apply_univ _]; exact measure_Ioo_lt_top⟩
  have hS : MeasurableSet {q : Amb n×ℝ | ‖q.1‖ = Real.sqrt n ∧ q.2 ∈ Ioo 0 u} :=
    (measurable_fst.norm (measurableSet_singleton (Real.sqrt n))).inter (measurable_snd measurableSet_Ioo)
  have hAe : ∀ᵐ q ∂μ.prod ν, ‖q.1‖ = Real.sqrt n ∧ q.2 ∈ Ioo 0 u :=
    (Measure.ae_prod_iff_ae_ae hS).mpr ((round_support n).mono fun x hx =>
      (ae_restrict_mem measurableSet_Ioo).mono fun l hl => ⟨hx,hl⟩)
  have hI : Integrable H (μ.prod ν) := Integrable.of_bound hH.aestronglyMeasurable (C*B)
    (hAe.mono fun q hq => by
      rw [show H q = Q q.2 q.1*D q.1 from rfl,norm_mul,Real.norm_eq_abs (Q q.2 q.1)]
      exact mul_le_mul (hQb q.2 hq.2.1 q.1 hq.1) (hDB _ (mem_sphere_zero_iff_norm.mpr hq.1))
        (norm_nonneg _) hC)
  have hLeft : (∫ x,Transport.integrateHeat u μ g x*D x ∂μ) =
      ∫ l,∫ x,H (x,l) ∂μ ∂ν := by
    rw [← integral_integral_swap hI]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    rw [integrateHeat,← integral_mul_const]
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun l hl => by simp only [H,Q,μ,heatApply,ite_eq_right hl.1.ne',smul_eq_mul]
  have hDz := roundH2D_smooth_ae f.property
  have hV : roundH2Value z =ᵐ[μ] f.val :=
    (memLp_roundSupport (round_support n) (SmoothSphereTests.smooth f).continuous).coeFn_toLp
  rw [hLeft]
  have hWeak := round_primitive_l2_weak hn F f hu
  have hPair (l : ℝ) (hl : l ∈ Ioo 0 u) :
      (∫ x,H (x,l) ∂μ) = ⟪roundH2D n z,roundHeatOperator (actual_heat_kernel hn) l F⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQe l hl.1,hDz] with x hx hy
    rw [hx,hy]
    rfl
  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono hPair)]
  change _ = _
  rw [show (∫ l,⟪roundH2D n z,roundHeatOperator (actual_heat_kernel hn) l F⟫_ℝ ∂ν) =
    ⟪roundH2Value z,F⟫_ℝ-⟪roundH2Value z,roundHeatOperator (actual_heat_kernel hn) u F⟫_ℝ from hWeak]
  rw [← inner_sub_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hV,hFe,hQe u hu,Lp.coeFn_sub F (roundHeatOperator (actual_heat_kernel hn) u F)]
    with x hx hy hq hSub
  rw [hSub,hx,Pi.sub_apply,hy,hq]
  rfl

end YauGap.Geometry
