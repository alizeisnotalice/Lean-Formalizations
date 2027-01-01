module

public import Gap.Geometry.RoundGradientHeatInterpolation
public import Gap.Geometry.TensorHeatHilbertSchmidt

/-! # A dimension-free second derivative estimate for true scalar heat -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Selection YauGap.Recovery

namespace YauGap.Geometry

variable {n : ℕ}

private theorem roundHeatApply_mono (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f g : Amb n → ℝ} (hf : Continuous f) (hg : Continuous g)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → f y ≤ g y) :
    heatApply (Heat.kernel n) t f x ≤ heatApply (Heat.kernel n) t g x := by
  let i : Amb n → Amb n × Amb n := fun y => (x,y)
  let k : Amb n × Amb n → ℝ := fun p => Heat.kernel n t p.1 p.2
  have hi : Continuous i := continuous_const.prodMk continuous_id
  have hk' : Continuous k := ((Heat.actual_heat_kernel hn).1 t ht).continuous
  have hk : Continuous (Heat.kernel n t x) := Continuous.comp (g := k) (f := i) hk' hi
  simp only [heatApply,ite_eq_right ht.ne']
  exact integral_mono_ae (round_integrable_of_continuous (hk.mul hf))
    (round_integrable_of_continuous (hk.mul hg))
    ((round_support n).mono fun y hy => mul_le_mul_of_nonneg_left (he y hy)
      (Heat.kernel_positive hn ht hx hy).le)

private theorem roundHeatApply_const (hn : 0 < n) {t : ℝ} (ht : 0 < t) (c : ℝ)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    heatApply (Heat.kernel n) t (fun _ => c) x = c := by
  simp only [heatApply,ite_eq_right ht.ne',integral_mul_const,Heat.kernel_mass hn ht hx,one_mul]

theorem hessS_eqOn_round (hn : 0 < n) {f g : Amb n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → f y = g y)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) : hessS f x = hessS g x :=
  covD_eqOn_round hn (contDiff_gradS hf) (contDiff_gradS hg) (fun _ hy => gradS_eqOn_round hn hf hg he hy) hx

theorem round_heat_hessian_square (hn : 0 < n) {s : ℝ} (hs : 0 < s)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    hsSq (hessS (heatApply (Heat.kernel n) s f) x) ≤
      heatApply (Heat.kernel n) s (fun y => hsSq (hessS f y)) x := by
  have hEq := hessS_eqOn_round hn (scalarRotationHeat_contDiff hn _ hf) ((Heat.heat_solves hn hf).2.1 s hs)
    (fun _ hy => scalarRotationHeat_eq_heatApply hn hs hf.continuous hy) hx
  have hh := hessS_scalarRotationHeat_hsSq hn (Real.toNNReal s) hf x
  have hc : Continuous (fun y => hsSq (hessS f y)) := by
    let L : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    exact ((L.continuous.comp (contDiff_covD (contDiff_gradS hf)).continuous).norm.pow 2)
  rw [hEq, scalarRotationHeat_eq_heatApply hn hs hc hx] at hh
  exact hh

/-- The second scalar bound in (T15), with constant two and no dimension
factor. It holds on the actual heat for every positive time. -/
theorem round_heat_pointwise_hessian_sup (hn : 0 < n) {t M : ℝ}
    (ht : 0 < t) (hM : 0 ≤ M) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ))
    (hBound : ∀ y, ‖y‖ = Real.sqrt (n : ℝ) → |f y| ≤ M) :
    ‖tensorCoordinates (hessS (heatApply (Heat.kernel n) t f) x)‖ ≤ 2*M/t := by
  let K := Heat.kernel n
  let u := fun r => heatApply K r f
  let G := hsSq (hessS (u t) x)
  let E := fun r y => ‖gradS (u r) y‖^2
  let H := fun r y => hsSq (hessS (u r) y)
  let F := fun r => heatApply K (t-r) (E r) x
  let R := fun r => -2 * heatApply K (t-r) (fun y => E r y + H r y) x
  let a : ℝ := t/4
  let b : ℝ := t/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b < t := by dsimp [b]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have hD (r : ℝ) (hr0 : 0 < r) (hrt : r < t) : HasDerivAt F (R r) r :=
    round_gradient_heat_interpolation_deriv hn hf hx hr0 hrt
  have hE (r : ℝ) (hr : 0 < r) : Continuous (E r) :=
    (contDiff_gradS ((Heat.heat_solves hn hf).2.1 r hr)).continuous.norm.pow 2
  have hH (r : ℝ) (hr : 0 < r) : Continuous (H r) := by
    let L : End n →L[ℝ] TensorCoordinates n := tensorCoordinates.toContinuousLinearMap
    exact (L.continuous.comp (contDiff_covD (contDiff_gradS ((Heat.heat_solves hn hf).2.1 r hr))).continuous).norm.pow 2
  have hR (r : ℝ) (hr0 : 0 < r) (hrt : r < t) : R r ≤ -2*G := by
    have htr := sub_pos.mpr hrt
    have hu := (Heat.heat_solves hn hf).2.1 r hr0
    have he (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : heatApply K (t-r) (u r) y = u t y := by
      have h := round_heatKernel_semigroup_smooth hn (Heat.actual_heat_kernel hn) (Heat.joint_laplacian hn)
        hf hr0 htr hy
      rw [sub_add_cancel] at h
      exact h.symm
    have hHess := hessS_eqOn_round hn ((Heat.heat_solves hn hu).2.1 _ htr)
      ((Heat.heat_solves hn hf).2.1 t ht) he hx
    have hh := round_heat_hessian_square hn htr hu hx
    rw [hHess] at hh
    have hMono := roundHeatApply_mono hn htr (hH r hr0) ((hE r hr0).add (hH r hr0)) hx
      (fun y _ => le_add_of_nonneg_left (sq_nonneg _))
    exact mul_le_mul_of_nonpos_left (hh.trans hMono) (by norm_num)
  have hFc : ContinuousOn F (Icc a b) := fun r hr =>
    (hD r (ha.trans_le hr.1) (hr.2.trans_lt hb)).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope F R hab hFc
    (fun r hr => hD r (ha.trans hr.1) (hr.2.trans hb))
  have h1 := hR c (ha.trans hc.1) (hc.2.trans hb)
  rw [hc'] at h1
  have h2 := (div_le_iff₀ (sub_pos.mpr hab)).mp h1
  have hFb : 0 ≤ F b := by
    have h := roundHeatApply_mono hn (sub_pos.mpr hb) (continuous_const (y := (0 : ℝ)))
      (hE b (ha.trans hab)) hx (fun _ _ => sq_nonneg _)
    rwa [roundHeatApply_const hn (sub_pos.mpr hb) 0 hx] at h
  have hFa : F a ≤ M^2/(2*a) := by
    have hta : 0 < t-a := sub_pos.mpr (hab.trans hb)
    have hBoundE (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) : E a y ≤ M^2/(2*a) := by
      have hg := round_heat_pointwise_gradient_sup hn ha hM hf hy hBound
      have hh := pow_le_pow_left₀ (norm_nonneg _) hg 2
      rwa [div_pow,Real.sq_sqrt (by positivity)] at hh
    have h := roundHeatApply_mono hn hta (hE a ha) continuous_const hx hBoundE
    rwa [roundHeatApply_const hn hta (M^2/(2*a)) hx] at h
  have h3 : (t/2)*G ≤ M^2/(t/2) := by
    have h4 : 2*(b-a)*G ≤ M^2/(2*a) := by nlinarith only [h2,hFb,hFa]
    have hba : 2*(b-a) = t/2 := by dsimp [a,b]; ring
    have haa : 2*a = t/2 := by dsimp [a]; ring
    rwa [hba,haa] at h4
  have h4 := (le_div_iff₀ (half_pos ht)).mp h3
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg (by positivity) ht.le)).mp
  rw [div_pow,le_div_iff₀ (sq_pos_of_pos ht)]
  change G*t^2 ≤ (2*M)^2
  nlinarith only [h4]

end YauGap.Geometry
