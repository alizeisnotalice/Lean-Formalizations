module

public import Gap.Angular.RotationScalarHeat
public import Gap.Geometry.TensorHeatJensen
public import Gap.Geometry.TensorHeatInfinitesimal
public import Gap.Geometry.HeatTraceActual

/-! # Pointwise first-derivative estimates for the actual scalar round heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

open YauGap.Selection YauGap.Recovery

variable {n : ℕ}

theorem scalarRotationHeat_eq_heatApply (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Continuous f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    scalarRotationHeat hn (Real.toNNReal t) f x = heatApply (Heat.kernel n) t f x := by
  have h := Heat.roundRotationHeat_integral_scalar hn ht hx hf.aestronglyMeasurable
  have hRot (g : TensorRotationGroup n) : ((roundRotationHeatLaw n hn).rotation g) x = (g : End n) x := rfl
  simp_rw [hRot] at h
  rw [heatApply, ite_eq_right ht.ne']
  unfold scalarRotationHeat tensorHeatLaw
  simpa only [roundRotationHeatLaw, roundRotationHeatProbability, smul_eq_mul] using h

theorem gradS_scalarRotationHeat_eq_heatApply (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    gradS (scalarRotationHeat hn (Real.toNNReal t) f) x = gradS (heatApply (Heat.kernel n) t f) x :=
  gradS_eqOn_round hn (scalarRotationHeat_contDiff hn _ hf)
    ((Heat.heat_solves hn hf).2.1 t ht)
    (fun _ hy => scalarRotationHeat_eq_heatApply hn ht hf.continuous hy) hx

theorem round_heat_grad_square (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    ‖gradS (heatApply (Heat.kernel n) t f) x‖ ^ 2 ≤
      heatApply (Heat.kernel n) t (fun y => ‖gradS f y‖ ^ 2) x := by
  have hc : Continuous (fun y => ‖gradS f y‖ ^ 2) := (contDiff_gradS hf).continuous.norm.pow 2
  rw [← gradS_scalarRotationHeat_eq_heatApply hn ht hf hx,
    ← scalarRotationHeat_eq_heatApply hn ht hc hx]
  exact gradS_scalarRotationHeat_normSq hn (Real.toNNReal t) hf x

theorem round_heat_pointwise_gradient_variance (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    2*t*‖gradS (heatApply (Heat.kernel n) t f) x‖ ^ 2 ≤
      heatApply (Heat.kernel n) t (fun y => f y ^ 2) x - heatApply (Heat.kernel n) t f x ^ 2 := by
  let K := Heat.kernel n
  let u := fun r => heatApply K r f
  let v := fun r z => u r z ^ 2
  let T := fun r => heatApply K (t-r) (v r) x
  let G := ‖gradS (u t) x‖ ^ 2
  let R := fun r => -2 * heatApply K (t-r) (fun y => ‖gradS (u r) y‖ ^ 2) x
  have hK := Heat.actual_heat_kernel hn
  have hLap := Heat.joint_laplacian hn
  have hE := actual_roundKernelEvolution hn
  let τ := Measure.dirac x
  have hP : IsProbabilityMeasure τ := Measure.dirac.isProbabilityMeasure
  have hS : ∀ᵐ z ∂τ, ‖z‖ = Real.sqrt (n : ℝ) :=
    (ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet).2 hx
  have hV (r : ℝ) (hr : r ∈ Icc 0 t) : ContDiff ℝ ∞ (v r) :=
    (round_heat_slices_contDiff hK hf hr.1).pow 2
  have hVj : ContinuousOn (Function.uncurry v)
      (Icc 0 t ×ˢ {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)}) :=
    ((hK.2.2.2 f hf).1.mono (prod_mono_left Icc_subset_Ici_self)).pow 2
  have hT : ContinuousOn T (Icc 0 t) := by
    have hC := heat_moving_supported_integral_continuous hn hP hS hK hV hVj
    simpa only [τ, integral_dirac, T] using hC
  have hTd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt T (R r) r := by
    have he := heat_variance_moving_derivative_of_support hn hP hS hK hLap hE hf hr.1 hr.2
    simpa only [τ, integral_dirac, T, R, v, u] using he
  have hR (r : ℝ) (hr : r ∈ Ioo 0 t) : R r ≤ -2*G := by
    have hp : 0 < t-r := sub_pos.mpr hr.2
    have hu := (Heat.heat_solves hn hf).2.1 r hr.1
    have hP' (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
        heatApply K (t-r) (u r) y = u t y := by
      have he := round_heatKernel_semigroup_smooth hn hK hLap hf hr.1 hp hy
      rw [sub_add_cancel t r] at he
      exact he.symm
    have hGr := gradS_eqOn_round hn ((hK.2.2.2 _ hu).2.1 _ hp) ((Heat.heat_solves hn hf).2.1 t ht)
      hP' hx
    have hh := round_heat_grad_square hn hp hu hx
    rw [hGr] at hh
    unfold R G
    exact mul_le_mul_of_nonpos_left hh (by norm_num)
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope T R ht hT hTd
  have h := hR c hc
  rw [hc', sub_zero] at h
  have h := (div_le_iff₀ ht).mp h
  have hZ (a : Amb n → ℝ) : heatApply (Heat.kernel n) 0 a = a := funext fun z => by simp [heatApply]
  unfold T v u G K at h
  simp only [sub_zero, sub_self, hZ] at h
  change _ ≤ -2 * ‖gradS (heatApply (Heat.kernel n) t f) x‖ ^ 2 * t at h
  nlinarith only [h]

theorem round_heat_pointwise_gradient_sup (hn : 0 < n) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hBound : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → |f y| ≤ M) :
    ‖gradS (heatApply (Heat.kernel n) t f) x‖ ≤ M / Real.sqrt (2*t) := by
  have hP : 0 ≤ heatApply (Heat.kernel n) t f x ^ 2 := sq_nonneg _
  have hM' (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : |f y ^ 2| ≤ M ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (f y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBound y hy) _
  have hc : Continuous (fun y => f y ^ 2) := hf.continuous.pow 2
  have hH := round_heatKernel_apply_abs_le (Heat.actual_heat_kernel hn)
    hc (M^2) hM' ht.le hx
  have hV := round_heat_pointwise_gradient_variance hn ht hf hx
  have hG : 2*t*‖gradS (heatApply (Heat.kernel n) t f) x‖ ^ 2 ≤ M ^ 2 :=
    hV.trans (by linarith only [hP,le_abs_self (heatApply (Heat.kernel n) t (fun y => f y ^ 2) x),hH])
  have ht' : 0 < 2*t := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hM (Real.sqrt_nonneg _))).mp
  rw [div_pow, Real.sq_sqrt ht'.le, le_div_iff₀ ht', mul_comm]
  exact hG

end YauGap.Geometry
