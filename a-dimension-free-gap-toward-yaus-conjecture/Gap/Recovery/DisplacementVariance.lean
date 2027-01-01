module

public import Gap.Geometry.RoundHeatGradient
public import Gap.Endpoint.ActualRoundHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ}

/-- Upper pointwise conditional variance under the actual round heat.
This is the conditional-variance term in (M.31). -/
theorem round_heat_variance_upper (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n}
    (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t (fun y => f y ^ 2) x - heatApply (kernel n) t f x ^ 2 ≤
      2*t*heatApply (kernel n) t (fun y => ‖gradS f y‖ ^ 2) x := by
  let K := kernel n
  let u := fun r => heatApply K r f
  let v := fun r z => u r z ^ 2
  let T := fun r => heatApply K (t-r) (v r) x
  let g := fun y => ‖gradS f y‖ ^ 2
  let R := fun r => -2 * heatApply K (t-r) (fun y => ‖gradS (u r) y‖ ^ 2) x
  have hK := actual_heat_kernel hn
  have hLap := joint_laplacian hn
  have hE := actual_roundKernelEvolution hn
  let μ := Measure.dirac x
  have hP : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hS : ∀ᵐ z ∂μ, ‖z‖ = Real.sqrt (n : ℝ) :=
    (ae_dirac_iff (isClosed_eq continuous_norm continuous_const).measurableSet).2 hx
  have hV (r : ℝ) (hr : r ∈ Icc 0 t) : ContDiff ℝ ∞ (v r) :=
    (round_heat_slices_contDiff hK hf hr.1).pow 2
  have hVj : ContinuousOn (Function.uncurry v)
      (Icc 0 t ×ˢ {y : Amb n | ‖y‖ = Real.sqrt (n : ℝ)}) :=
    ((hK.2.2.2 f hf).1.mono (prod_mono_left Icc_subset_Ici_self)).pow 2
  have hT : ContinuousOn T (Icc 0 t) := by
    have hC := heat_moving_supported_integral_continuous hn hP hS hK hV hVj
    simpa only [μ, integral_dirac, T] using hC
  have hTd (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt T (R r) r := by
    have he := heat_variance_moving_derivative_of_support hn hP hS hK hLap hE hf hr.1 hr.2
    simpa only [μ, integral_dirac, T, R, v, u] using he
  have hR (r : ℝ) (hr : r ∈ Ioo 0 t) : -2 * heatApply K t g x ≤ R r := by
    have hp : 0 < t-r := sub_pos.mpr hr.2
    have hu := (heat_solves hn hf).2.1 r hr.1
    have hg : ContDiff ℝ ∞ g := by
      have hs := ContDiff.inner ℝ (contDiff_gradS hf) (contDiff_gradS hf)
      simpa only [real_inner_self_eq_norm_sq] using hs
    have hgp := (heat_solves hn hg).2.1 r hr.1
    have he := round_heat_apply_mono hn hp.le ((contDiff_gradS hu).continuous.norm.pow 2)
      hgp.continuous (fun y hy => round_heat_grad_square hn hr.1 hf hy) hx
    have hQ := round_heatKernel_semigroup_smooth hn hK hLap hg hr.1 hp hx
    rw [sub_add_cancel] at hQ
    change heatApply K (t-r) (fun y => ‖gradS (u r) y‖ ^ 2) x ≤
      heatApply K (t-r) (heatApply K r g) x at he
    rw [← hQ] at he
    exact mul_le_mul_of_nonpos_left he (by norm_num)
  obtain ⟨a,ha,hEq⟩ := exists_hasDerivAt_eq_slope T R ht hT hTd
  have h := hR a ha
  rw [hEq, sub_zero] at h
  have h' := (le_div_iff₀ ht).mp h
  have hZ (a : Amb n → ℝ) : heatApply K 0 a = a := funext fun z => by simp [heatApply]
  unfold T v u at h'
  simp only [sub_zero, sub_self, hZ] at h'
  change -2 * heatApply K t g x * t ≤ _ at h'
  nlinarith only [h']

end YauGap.Recovery
