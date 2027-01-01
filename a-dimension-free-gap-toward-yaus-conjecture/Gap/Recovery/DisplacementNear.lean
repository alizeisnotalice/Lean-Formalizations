module

public import Gap.Recovery.DisplacementHeatChain
public import Gap.Recovery.RoundActualHeat

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter MeasureTheory Set Metric Geometry Selection Heat
open scoped ContDiff Topology

variable {n : ℕ}

def nearDisplacementGradient (f : Amb n → ℝ) (d z : ℝ) (x : Amb n) : ℝ :=
  if |f x-z| ≤ d then ‖gradS f x‖ ^ 2 else 0

def displacementRangeError (f ρ b : Amb n → ℝ) (s c C : ℝ) (x : Amb n) : ℝ :=
  if f x ∈ Icc (c/2) (2*C) then ‖gradS f x‖ ^ 2 + |ρ x * b x|/s else 0

theorem bounded_round_measurable_toLp {g : Amb n → ℝ} (hg : Measurable g) {B : ℝ}
    (hBound : ∀ x, ‖x‖ = Real.sqrt n → |g x| ≤ B) : MemLp g 2 (round n) := by
  refine MemLp.of_bound hg.aestronglyMeasurable B ((round_support n).mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hBound x hx

theorem roundHeat_scaled_bounded_continuous (hn : 0 < n) {g : Amb n → ℝ}
    (hg : MemLp g 2 (round n)) {t : ℝ} (ht : 0 < t) {y : Amb n} (hy : ‖y‖ = Real.sqrt n) :
    ContinuousOn (fun r => heatApply (kernel n) (r*t) g y) (Ioi 0) := by
  let G := hg.toLp g
  have hG := actual_roundHeat_jointContinuous hn G
  have hMap : MapsTo (fun r : ℝ => (r*t,y)) (Ioi 0)
      (Ioi 0 ×ˢ {x | ‖x‖ = Real.sqrt n}) := fun r hr => ⟨mul_pos hr ht,hy⟩
  have hC := hG.comp ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn hMap
  apply hC.congr
  intro r hr
  exact congrFun (heatApply_congr_ae_of_ne_zero (kernel n) (mul_pos hr ht).ne'
    (hg.coeFn_toLp.symm)) y

theorem nearDisplacementGradient_memLp {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) (d z : ℝ) :
    MemLp (nearDisplacementGradient f d z) 2 (round n) := by
  let P (x : Amb n) := ‖gradS f x‖ ^ 2
  have hP : Continuous P := (contDiff_gradS hf).continuous.norm.pow 2
  have hM : MeasurableSet {x : Amb n | |f x-z| ≤ d} :=
    measurableSet_le ((hf.continuous.sub continuous_const).abs.measurable) measurable_const
  have hg : Measurable (nearDisplacementGradient f d z) := hP.measurable.indicator hM
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hP.continuousOn
  apply bounded_round_measurable_toLp hg (B := max B 0)
  intro x hx
  by_cases h : |f x-z| ≤ d
  · change |(if |f x-z| ≤ d then P x else 0)| ≤ _
    rw [ite_eq_left h, ← Real.norm_eq_abs]
    exact (hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_left _ _)
  · simp [nearDisplacementGradient,h]

theorem displacementRangeError_memLp {f ρ b : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hρ : Continuous ρ) (hb : Continuous b) (s c C : ℝ) :
    MemLp (displacementRangeError f ρ b s c C) 2 (round n) := by
  let P (x : Amb n) := ‖gradS f x‖ ^ 2 + |ρ x * b x|/s
  have hP : Continuous P := ((contDiff_gradS hf).continuous.norm.pow 2).add
    ((hρ.mul hb).abs.div_const _)
  have hM : MeasurableSet {x : Amb n | f x ∈ Icc (c/2) (2*C)} :=
    measurableSet_Icc.preimage hf.continuous.measurable
  have hEq : displacementRangeError f ρ b s c C = ({x : Amb n | f x ∈ Icc (c/2) (2*C)}).indicator P := by
    funext x
    by_cases h : f x ∈ Icc (c/2) (2*C)
    · rw [indicator_of_mem (show x ∈ {x | f x ∈ Icc (c/2) (2*C)} from h)]
      simp [displacementRangeError, h, P]
    · rw [indicator_of_notMem (show x ∉ {x | f x ∈ Icc (c/2) (2*C)} from h)]
      simp [displacementRangeError, h]
  have hg : Measurable (displacementRangeError f ρ b s c C) := hEq.symm ▸ hP.measurable.indicator hM
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hP.continuousOn
  apply bounded_round_measurable_toLp hg (B := max B 0)
  intro x hx
  by_cases h : f x ∈ Icc (c/2) (2*C)
  · change |(if f x ∈ Icc (c/2) (2*C) then P x else 0)| ≤ _
    rw [ite_eq_left h, ← Real.norm_eq_abs]
    exact (hB x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_left _ _)
  · simp [displacementRangeError,h]

theorem integrable_heatKernel_times {g : Amb n → ℝ} (hg : Integrable g (round n))
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) (y : Amb n) :
    Integrable (fun x => kernel n t y x * g x) (round n) := by
  have hSupport : ∀ᵐ x ∂round n, x ∈ sphere (0 : Amb n) (Real.sqrt n) :=
    (round_support n).mono fun _ hx => mem_sphere_zero_iff_norm.mpr hx
  have h := integrable_smul_of_continuousOn_compact_support (isCompact_sphere _ _) hSupport
    (kernel_slice hn ht y).continuous.continuousOn hg
  simpa only [smul_eq_mul, mul_comm] using h

/-- The time-integrated near-displacement estimate before averaging over
starting points. The source and the gradient budget are localized to
the amplitude window from (M.24). -/
theorem narrow_displacement_heat_bound {c C : ℝ} (hc : 0 < c) (hC : c ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n →
      ∀ {f ρ b : Amb n → ℝ}, ContDiff ℝ ∞ f → Continuous ρ → Continuous b →
      ∀ (s t h : ℝ), 0 < s → 0 < t → 0 < h →
      (∀ x, ‖x‖ = Real.sqrt n → ρ x * b x = -s * lapS f x) →
      ∀ (d : ℝ), 0 < d → d < c/8 → ∀ z ∈ Icc c C,
      ∀ y : Amb n, ‖y‖ = Real.sqrt n →
      t * (∫ r in h..2*h, heatApply (kernel n) (r*t) (nearDisplacementGradient f d z) y) ≤
        2*K*d + (K*d*t) *
          ∫ r in h..2*h, heatApply (kernel n) (r*t) (displacementRangeError f ρ b s c C) y := by
  obtain ⟨K,hK,hPrim⟩ := narrow_displacement_primitive hc hC
  refine ⟨K,hK,?_⟩
  intro n hn f ρ b hf hρ hb s t h hs ht hh hCharge d hd hd' z hz y hy
  let H := displacementPrimitive c C d z
  obtain ⟨hH,_,hBounds⟩ := hPrim d hd hd' z hz
  let fN := nearDisplacementGradient f d z
  let fE := displacementRangeError f ρ b s c C
  let F := H ∘ f
  let V := fun r => heatApply (kernel n) (r*t) F y
  let D := fun r => t * heatApply (kernel n) (r*t) (lapS F) y
  let N := fun r => heatApply (kernel n) (r*t) fN y
  let E := fun r => heatApply (kernel n) (r*t) fE y
  have hFL : ContDiff ℝ ∞ F := hH.comp hf
  have hNlp : MemLp fN 2 (round n) := nearDisplacementGradient_memLp hf d z
  have hElp : MemLp fE 2 (round n) := displacementRangeError_memLp hf hρ hb s c C
  have hNInt : IntervalIntegrable N volume h (2*h) :=
    ((roundHeat_scaled_bounded_continuous hn hNlp ht hy).mono
      (show Icc h (2*h) ⊆ Ioi 0 from fun _ hr => hh.trans_le hr.1)).intervalIntegrable_of_Icc (by linarith)
  have hEInt : IntervalIntegrable E volume h (2*h) :=
    ((roundHeat_scaled_bounded_continuous hn hElp ht hy).mono
      (show Icc h (2*h) ⊆ Ioi 0 from fun _ hr => hh.trans_le hr.1)).intervalIntegrable_of_Icc (by linarith)
  have hDInt : IntervalIntegrable D volume h (2*h) := by
    have hL := Geometry.contDiff_lapS hFL
    have hLp := Moving.memLp_roundSupport (round_support n) hL.continuous
    exact (((roundHeat_scaled_bounded_continuous hn hLp ht hy).const_mul t).mono
      (show Icc h (2*h) ⊆ Ioi 0 from fun _ hr => hh.trans_le hr.1)).intervalIntegrable_of_Icc (by linarith)
  have hDer (r : ℝ) (hr : r ∈ Icc h (2*h)) : HasDerivAt V (D r) r := by
    have h := roundHeat_derivative_source hn (mul_pos (hh.trans_le hr.1) ht) hy hFL
    have h' := h.comp r ((hasDerivAt_id' r).mul_const t)
    exact h'.congr_deriv (by simp only [D, one_mul]; ring)
  have hPoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      t * fN x ≤ t * lapS F x + (K*d*t)*fE x := by
    have ⟨_,hDeriv,hZero,hSecond⟩ := hBounds (f x)
    have hLap := lapS_comp_real hn hH hf hx
    have hLap' : lapS f x = -(ρ x*b x)/s := by rw [hCharge x hx]; field_simp
    have hN : fN x = (if |f x-z| ≤ d then 1 else 0) * ‖gradS f x‖ ^ 2 := by
      unfold fN nearDisplacementGradient
      split_ifs <;> simp
    rw [hN, show lapS F x = _ from hLap, hLap']
    by_cases hwin : f x ∈ Icc (c/2) (2*C)
    · simp only [hwin, ite_true, mul_one] at hSecond
      simp only [fE, displacementRangeError, hwin, ite_true]
      have hGrad := mul_le_mul_of_nonneg_right hSecond (sq_nonneg ‖gradS f x‖)
      have hErr : -(K*d*(|ρ x*b x|/s)) ≤ deriv H (f x) * (-(ρ x*b x)/s) := by
        have hh := neg_abs_le (deriv H (f x) * (-(ρ x*b x)/s))
        rw [abs_mul, abs_div, abs_neg, abs_of_pos hs] at hh
        exact (neg_le_neg (mul_le_mul_of_nonneg_right hDeriv (div_nonneg (abs_nonneg _) hs.le))).trans hh
      have hAcc := mul_le_mul_of_nonneg_left hGrad ht.le
      have hErr' := mul_le_mul_of_nonneg_left hErr ht.le
      linarith only [hAcc,hErr']
    · have hZero' := hZero hwin
      simp only [hwin, ite_false, mul_zero, sub_zero] at hSecond
      have hMain := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hSecond (sq_nonneg ‖gradS f x‖)) ht.le
      simpa only [fE, displacementRangeError, hwin, ite_false, mul_zero, zero_mul, add_zero, hZero'] using hMain
  have hTime (r : ℝ) (hr : r ∈ Icc h (2*h)) : t * N r ≤ D r + (K*d*t)*E r := by
    have hrt : 0 < r*t := mul_pos (hh.trans_le hr.1) ht
    have hNa := integrable_heatKernel_times (hNlp.integrable (by norm_num)) hn hrt y
    have hEa := integrable_heatKernel_times (hElp.integrable (by norm_num)) hn hrt y
    have hDa : Integrable (fun x => kernel n (r*t) y x * lapS F x) (round n) :=
      round_integrable_of_continuous ((kernel_slice hn hrt y).continuous.mul
        (Geometry.contDiff_lapS hFL).continuous)
    change t * heatApply (kernel n) (r*t) fN y ≤
      t * heatApply (kernel n) (r*t) (lapS F) y + (K*d*t)*heatApply (kernel n) (r*t) fE y
    simp only [heatApply, ite_eq_right hrt.ne']
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hDa.const_mul t) (hEa.const_mul (K*d*t))]
    apply integral_mono_ae (hNa.const_mul t) ((hDa.const_mul t).add (hEa.const_mul (K*d*t)))
    apply (round_support n).mono
    intro x hx
    have hI := mul_le_mul_of_nonneg_left (hPoint x hx) (kernel_positive hn hrt hy hx).le
    change t*(kernel n (r*t) y x*fN x) ≤
      t*(kernel n (r*t) y x*lapS F x) + (K*d*t)*(kernel n (r*t) y x*fE x)
    nlinarith only [hI]
  have hIneq : t * (∫ r in h..2*h, N r) ≤ (∫ r in h..2*h, D r) +
      (K*d*t) * (∫ r in h..2*h, E r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hDInt (hEInt.const_mul (K*d*t))]
    exact intervalIntegral.integral_mono_on (by linarith) (hNInt.const_mul t)
      (hDInt.add (hEInt.const_mul (K*d*t))) hTime
  have hFTC : (∫ r in h..2*h, D r) = V (2*h)-V h := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hDInt
    intro r hr
    rw [uIcc_of_le (by linarith : h ≤ 2*h)] at hr
    exact hDer r hr
  have hV (r : ℝ) (hr : 0 < r) : |V r| ≤ K*d :=
    round_heatKernel_apply_abs_le (actual_heat_kernel hn) hFL.continuous _ (fun x _ => (hBounds (f x)).1)
      (mul_pos hr ht).le hy
  rw [hFTC] at hIneq
  have hV₁ := (le_abs_self (V (2*h))).trans (hV (2*h) (by positivity))
  have hV₀ := (neg_le_abs (V h)).trans (hV h hh)
  linarith only [hIneq, hV₁, hV₀]

end YauGap.Recovery
