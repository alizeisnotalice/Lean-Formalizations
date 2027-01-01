module

public import Gap.Recovery.DisplacementTrace

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

theorem round_heat_jensen_square (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    {f : Amb n → ℝ} (hf : Continuous f) {x : Amb n} (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
    heatApply (kernel n) t f x ^ 2 ≤ heatApply (kernel n) t (fun y => f y^2) x := by
  have hK := (kernel_slice hn ht x).continuous
  simp only [heatApply, ite_eq_right ht.ne']
  exact weighted_square_jensen (round_integrable_of_continuous hK)
    ((round_support n).mono fun y hy => (kernel_positive hn ht hx hy).le)
    ((actual_heat_kernel hn).2.2.1 t ht x hx)
    (round_integrable_of_continuous (hK.mul hf))
    (round_integrable_of_continuous (hK.mul (hf.pow 2)))

/-- The scalar trace bound (M.32) at an independent averaging scale q.
The original measure may be singular and no comparison to it from its
heated measure is required. -/
theorem round_heat_displacement_moment (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D β T r q : ℝ} (hD : 0 ≤ D) (hβ₀ : 0 ≤ β) (hβ : β < 1)
    (hr : 0 < r) (hrT : r ≤ T) (hq : 0 < q) (hqT : q ≤ T)
    (hDensity : ∀ l > 0, l ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n l y x ∂μ) ≤ D*l^(-β)) :
    let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
    let L := ∫ x, f x^2 ∂round n
    (∫ y, heatApply (kernel n) r (fun x => f x^2) y ∂μ) ≤
      (2 + 12/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * q^(1-β)*E + 4*D*q^(-β)*L := by
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let L := ∫ x, f x^2 ∂round n
  let C := 2/(1-(2 : ℝ)^(-((1-β)/2)))^2
  change _ ≤ (2+12/(1-(2 : ℝ)^(-((1-β)/2)))^2)*D*q^(1-β)*E + 4*D*q^(-β)*L
  rw [show 12/(1-(2 : ℝ)^(-((1-β)/2)))^2 = 6*C by unfold C; ring]
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := by positivity
  by_cases hqr : q ≤ r
  · have hLarge := integral_heat_on_supported_le hn hμ (hf.continuous.pow 2)
      (fun x _ => sq_nonneg (f x)) hr (hDensity r hr hrT)
    have hPower := Real.rpow_le_rpow_of_nonpos hq hqr (neg_nonpos.mpr hβ₀)
    have hL₁ := mul_le_mul_of_nonneg_right hPower (show 0 ≤ D*L by positivity)
    have hL₂ : 0 ≤ D*q^(-β)*L := by positivity
    have hG : 0 ≤ (2+6*C)*D*q^(1-β)*E := by positivity
    change (∫ y, heatApply (kernel n) r (fun x => f x^2) y ∂μ) ≤ D*r^(-β)*L at hLarge
    linarith only [hLarge,hL₁,hL₂,hG]
  have hrq : r ≤ q := le_of_not_ge hqr
  have hPower : r^(1-β) ≤ q^(1-β) := Real.rpow_le_rpow hr.le hrq (by linarith only [hβ])
  let G := fun x => ‖gradS f x‖ ^ 2
  have hG : ContDiff ℝ ∞ G := by
    have he := ContDiff.inner ℝ (contDiff_gradS hf) (contDiff_gradS hf)
    simpa only [real_inner_self_eq_norm_sq] using he
  let P := heatApply (kernel n)
  have hint {l : ℝ} (hl : 0 < l) {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) :
      Integrable (P l g) μ :=
    (memLp_roundSupport hμ ((heat_solves hn hg).2.1 l hl).continuous).integrable (by norm_num)
  have hintSq {l : ℝ} (hl : 0 < l) :
      Integrable (fun y => P l f y ^ 2) μ :=
    (memLp_roundSupport hμ (((heat_solves hn hf).2.1 l hl).continuous.pow 2)).integrable (by norm_num)
  have hintErr {l : ℝ} (hl : 0 < l) :
      Integrable (fun y => (f y - P l f y)^2) μ :=
    (memLp_roundSupport hμ ((hf.continuous.sub ((heat_solves hn hf).2.1 l hl).continuous).pow 2)).integrable (by norm_num)
  have hintf : Integrable (fun y => f y^2) μ :=
    (memLp_roundSupport hμ (hf.continuous.pow 2)).integrable (by norm_num)
  have hVar : (∫ y, P r (fun z => f z^2) y ∂μ) ≤
      (∫ y, P r f y^2 ∂μ) + 2*r*(∫ y, P r G y ∂μ) := by
    rw [← integral_const_mul, ← integral_add (hintSq hr) ((hint hr hG).const_mul (2*r))]
    apply integral_mono_ae (hint hr (hf.pow 2)) ((hintSq hr).add ((hint hr hG).const_mul (2*r)))
    exact hμ.mono fun y hy => by
      have hv := round_heat_variance_upper hn hr hf hy
      change P r (fun z => f z^2) y ≤ P r f y^2 + 2*r*P r G y
      linarith only [hv]
  have hPr : (∫ y, P r f y^2 ∂μ) ≤
      2*(∫ y, (f y - P r f y)^2 ∂μ) + 2*(∫ y, f y^2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hintErr hr).const_mul 2) (hintf.const_mul 2)]
    apply integral_mono (hintSq hr) (((hintErr hr).const_mul 2).add (hintf.const_mul 2))
    intro y
    change P r f y^2 ≤ 2*(f y - P r f y)^2 + 2*f y^2
    nlinarith only [sq_nonneg (2*f y-P r f y)]
  have hF : (∫ y, f y^2 ∂μ) ≤
      2*(∫ y, (f y - P q f y)^2 ∂μ) + 2*(∫ y, P q f y^2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hintErr hq).const_mul 2) ((hintSq hq).const_mul 2)]
    apply integral_mono hintf (((hintErr hq).const_mul 2).add ((hintSq hq).const_mul 2))
    intro y
    change f y^2 ≤ 2*(f y - P q f y)^2 + 2*P q f y^2
    nlinarith only [sq_nonneg (f y-2*P q f y)]
  have hPq : (∫ y, P q f y^2 ∂μ) ≤ D*q^(-β)*L :=
    (integral_mono_ae (hintSq hq) (hint hq (hf.pow 2))
      (hμ.mono fun y hy => round_heat_jensen_square hn hq hf.continuous hy)).trans
      (integral_heat_on_supported_le hn hμ (hf.continuous.pow 2)
        (fun x _ => sq_nonneg (f x)) hq (hDensity q hq hqT))
  have hMeanR := round_heat_displacement_mean_coefficient hn hμ hf hD hβ hr hrT hDensity
  have hMeanQ := round_heat_displacement_mean_coefficient hn hμ hf hD hβ hq hqT hDensity
  have hVarBound : 2*r*(∫ y, P r G y ∂μ) ≤ 2*D*q^(1-β)*E := by
    have h := integral_heat_on_supported_le hn hμ hG.continuous
      (fun x _ => sq_nonneg (‖gradS f x‖)) hr (hDensity r hr hrT)
    have hPower' : r^(-β)*r = r^(1-β) := by
      calc
        _ = r^(-β)*r^(1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
    calc
      _ ≤ 2*r*(D*r^(-β)*E) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2*D*r^(1-β)*E := by rw [← hPower']; ring
      _ ≤ _ := by
        rw [show 2*D*r^(1-β)*E = (2*D*E)*r^(1-β) by ring,
          show 2*D*q^(1-β)*E = (2*D*E)*q^(1-β) by ring]
        exact mul_le_mul_of_nonneg_left hPower (by positivity)
  have hRBound : (∫ y, (f y - P r f y)^2 ∂μ) ≤ C*D*q^(1-β)*E := by
    apply hMeanR.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower (by positivity)) hE
  linarith only [hVar,hPr,hF,hPq,hVarBound,hRBound,hMeanQ]

end YauGap.Recovery
