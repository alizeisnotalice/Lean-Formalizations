module

public import Gap.Moving.RoundChain
public import Gap.Moving.KernelWeightedTime
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace Set
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Selection

variable {n : ℕ} {x : Amb n}

theorem heatApply_hasDerivAt_input_lap (hn : 0 < n) {F : Amb n → ℝ}
    (hF : ContDiff ℝ ∞ F) {t : ℝ} (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n) :
    HasDerivAt (fun r => heatApply (kernel n) r F x)
      (∫ y, kernel n t x y * lapS F y ∂round n) t := by
  have hFi : Integrable F (round n) := (isotropic_round_stress hn).integrable hF.continuous
  have hd := heat_integral_hasDerivAt hn ht hx (round_support n) hFi
  let K := kernel n t x
  have hK : ContDiff ℝ ∞ K := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  have h₁ := round_green hn hK hF
  have h₂ := round_green hn hF hK
  have hSym : (∫ y, ⟪gradS K y,gradS F y⟫_ℝ ∂round n) =
      ∫ y, ⟪gradS F y,gradS K y⟫_ℝ ∂round n :=
    integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
  rw [h₁,h₂,neg_inj] at hSym
  have he : (∫ y, lapS K y * F y ∂round n) = ∫ y, K y * lapS F y ∂round n := by
    rw [← hSym]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [show (∫ y, lapS (kernel n t x) y * F y ∂round n) = _ from he] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with r hr
  rw [heatApply,ite_eq_right hr.ne']

/-- A scalar exponential barrier for the genuine round heat flow. -/
theorem heatApply_le_exp_of_lap_le (hn : 0 < n) {F : Amb n → ℝ} (hF : ContDiff ℝ ∞ F)
    {V : ℝ} (hV : ∀ y : Amb n, ‖y‖ = Real.sqrt n → lapS F y ≤ V * F y)
    {t : ℝ} (ht : 0 ≤ t) (hx : ‖x‖ = Real.sqrt n) :
    heatApply (kernel n) t F x ≤ Real.exp (V*t) * F x := by
  let q := fun r => heatApply (kernel n) r F x
  let G := fun r => Real.exp (-(V*r)) * q r
  have hct : ContinuousOn q (Icc 0 t) := by
    have he := (heat_continuous hn hF).comp
      ((continuous_id.prodMk continuous_const).continuousOn (s := Icc 0 t))
      (fun r hr => ⟨hr.1,hx⟩)
    exact he
  have hGct : ContinuousOn G (Icc 0 t) := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id).neg).continuousOn.mul hct
  have hD (r : ℝ) (hr : 0 < r) :
      HasDerivAt G (Real.exp (-(V*r)) *
        ((∫ y, kernel n r x y * lapS F y ∂round n) - V * q r)) r := by
    have h₁ : HasDerivAt (fun w : ℝ => Real.exp (-(V*w))) (-(V * Real.exp (-(V*r)))) r := by
      have he : HasDerivAt (fun w : ℝ => -(V*w)) (-V) r := by
        have hs := (hasDerivAt_id r).const_mul (-V)
        simpa only [id_eq,mul_one,neg_mul] using hs
      convert he.exp using 1
      ring
    have hp := h₁.mul (heatApply_hasDerivAt_input_lap hn hF hr hx)
    convert hp using 1
    ring
  have hMon : AntitoneOn G (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hGct
    · intro r hr
      rw [interior_Icc] at hr
      exact (hD r hr.1).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      rw [(hD r hr.1).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      rw [sub_nonpos]
      have hInt₁ := (isotropic_round_stress hn).integrable
        (((series_smooth hn 0 0 hr.1).continuous.comp (coord_smooth x).continuous).mul
          (YauGap.Geometry.contDiff_lapS hF).continuous)
      have hInt₂ := (isotropic_round_stress hn).integrable
        (((series_smooth hn 0 0 hr.1).continuous.comp (coord_smooth x).continuous).mul
          (hF.continuous.const_mul V))
      have hcomp : (∫ y, kernel n r x y * lapS F y ∂round n) ≤
        ∫ y, kernel n r x y * (V * F y) ∂round n := by
        apply integral_mono_ae hInt₁ hInt₂
        filter_upwards [round_support n] with y hy
        exact mul_le_mul_of_nonneg_left (hV y hy) (kernel_positive hn hr.1 hx hy).le
      have hq : q r = ∫ y, kernel n r x y * F y ∂round n := by
        change heatApply (kernel n) r F x = _
        rw [heatApply,ite_eq_right hr.1.ne']
      rwa [hq, ← integral_const_mul, show (fun y => V * (kernel n r x y * F y)) =
        (fun y => kernel n r x y * (V * F y)) by funext y; ring]
  have h := hMon ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht
  change Real.exp (-(V*t)) * q t ≤ Real.exp (-(V*0)) * q 0 at h
  have hq₀ : q 0 = F x := by
    change heatApply (kernel n) 0 F x = _
    rw [heatApply,ite_eq_left rfl]
  rw [hq₀,mul_zero,neg_zero,Real.exp_zero,one_mul] at h
  have hs := mul_le_mul_of_nonneg_left h (Real.exp_pos (V*t)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hs
  exact hs

/-- Exponential moment bound for the displacement of a smooth observable. -/
theorem round_heat_exp_moment (hn : 0 < n) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {r D t h : ℝ} (hr : 0 ≤ r) (hD : 0 ≤ D) (ht : 0 < t) (hh : 0 < h)
    (hx : ‖x‖ = Real.sqrt n)
    (hgrad : ∀ y : Amb n, ‖y‖ = Real.sqrt n → ‖gradS g y‖^2 ≤ D/t)
    (hlap : ∀ y : Amb n, ‖y‖ = Real.sqrt n → |lapS g y| ≤ D/t) :
    (∫ y, kernel n h x y * Real.exp (r*g y) ∂round n) ≤
      Real.exp ((D/t)*(r+r^2)*h) * Real.exp (r*g x) := by
  let φ := fun z : ℝ => Real.exp (r*z)
  have hφ : ContDiff ℝ ∞ φ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hφ₁ (z : ℝ) : HasDerivAt φ (r * φ z) z := by
    have hd := ((hasDerivAt_id z).const_mul r).exp
    simpa only [id_eq,mul_one,mul_comm (Real.exp _)] using hd
  have hdφ : deriv φ = fun z => r*φ z := funext fun z => (hφ₁ z).deriv
  have hφ₂ (z : ℝ) : deriv (deriv φ) z = r^2*φ z := by
    rw [hdφ, ((hφ₁ z).const_mul r).deriv]
    ring
  have hF : ContDiff ℝ ∞ (φ ∘ g) := hφ.comp hg
  have hsub (y : Amb n) (hy : ‖y‖ = Real.sqrt n) :
      lapS (φ ∘ g) y ≤ ((D/t)*(r+r^2)) * (φ ∘ g) y := by
    rw [round_lap_chain hn hg hφ hy, hφ₂, hdφ]
    change (r*φ (g y))*lapS g y + (r^2*φ (g y))*‖gradS g y‖^2 ≤ _
    have hφ₀ : 0 ≤ φ (g y) := (Real.exp_pos _).le
    have h₁ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hlap y hy))
      (mul_nonneg hr hφ₀)
    have h₂ := mul_le_mul_of_nonneg_left (hgrad y hy) (mul_nonneg (sq_nonneg r) hφ₀)
    exact (add_le_add h₁ h₂).trans_eq (by change _ = ((D/t)*(r+r^2))*φ (g y); ring)
  have he := heatApply_le_exp_of_lap_le hn hF hsub hh.le hx
  rw [heatApply,ite_eq_right hh.ne'] at he
  exact he

theorem round_heat_oneSided_tail (hn : 0 < n) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g)
    {D t h B : ℝ} (hD : 0 < D) (ht : 0 < t) (hh : 0 < h)
    (hx : ‖x‖ = Real.sqrt n) (hB : 2*(D/t)*h ≤ B)
    (hgrad : ∀ y : Amb n, ‖y‖ = Real.sqrt n → ‖gradS g y‖^2 ≤ D/t)
    (hlap : ∀ y : Amb n, ‖y‖ = Real.sqrt n → |lapS g y| ≤ D/t) :
    (∫ y in {y | B ≤ g y-g x}, kernel n h x y ∂round n) ≤
      Real.exp (-(B^2*t)/(16*D*h)) := by
  let δ := (D/t)*h
  have hδ : 0 < δ := mul_pos (div_pos hD ht) hh
  have hB₀ : 0 < B := (mul_pos (by norm_num : (0 : ℝ) < 2) hδ).trans_le (by
    change _ ≤ B; linarith only [hB])
  let r := B/(4*δ)
  have hr : 0 < r := div_pos hB₀ (by positivity)
  let S := {y : Amb n | B ≤ g y-g x}
  have hS : MeasurableSet S := measurableSet_le measurable_const
    (hg.continuous.measurable.sub measurable_const)
  let K := kernel n h x
  let V := fun y : Amb n => Real.exp (-(r*(B+g x))) * (K y * Real.exp (r*g y))
  have hK : Continuous K := (series_smooth hn 0 0 hh).continuous.comp (coord_smooth x).continuous
  have hVi : Integrable V (round n) := (isotropic_round_stress hn).integrable
    (continuous_const.mul (hK.mul (Real.continuous_exp.comp (continuous_const.mul hg.continuous))))
  have hV₀ : 0 ≤ᵐ[round n] V := by
    filter_upwards [round_support n] with y hy
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (kernel_positive hn hh hx hy).le (Real.exp_pos _).le)
  have hmark : (∫ y in S, K y ∂round n) ≤ ∫ y, V y ∂round n := by
    refine (integral_mono_ae ((isotropic_round_stress hn).integrable hK).restrict
      hVi.restrict ?_).trans (setIntegral_le_integral hVi hV₀)
    have hSphere := ae_restrict_of_ae (s := S) (round_support n)
    filter_upwards [ae_restrict_mem hS,hSphere] with y hy hyS
    change B ≤ g y-g x at hy
    change K y ≤ Real.exp (-(r*(B+g x))) * (K y * Real.exp (r*g y))
    rw [mul_left_comm,← Real.exp_add]
    have he : 0 ≤ -(r*(B+g x)) + r*g y := by
      have hR := mul_le_mul_of_nonneg_left (show B+g x ≤ g y by linarith) hr.le
      linarith only [hR]
    exact le_mul_of_one_le_right (kernel_positive hn hh hx hyS).le (Real.one_le_exp he)
  have hsecond : (∫ y, V y ∂round n) ≤ Real.exp (δ*(r+r^2)-r*B) := by
    unfold V
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (round_heat_exp_moment hn hg hr.le hD.le ht hh hx hgrad hlap)
      (Real.exp_pos _).le).trans_eq
    rw [← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp [δ]
    ring
  have hExp : δ*(r+r^2)-r*B ≤ -(B^2*t)/(16*D*h) := by
    have hB' : 2*δ ≤ B := by dsimp [δ]; linarith only [hB]
    have he : -(B^2*t)/(16*D*h) = -(B^2)/(16*δ) := by
      dsimp [δ]
      field_simp
    rw [he]
    unfold r
    apply sub_nonneg.mp
    have hKey : 0 ≤ B*(B-2*δ)/(8*δ) :=
      div_nonneg (mul_nonneg hB₀.le (sub_nonneg.mpr hB')) (by positivity)
    convert hKey using 1
    field_simp
    ring
  exact hmark.trans (hsecond.trans (Real.exp_le_exp.mpr hExp))

end YauGap.Moving
