module

public import Gap.Recovery.DisplacementMean

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- The conditional second moment is the sum of the true heat variance
and the squared change of the conditional mean. -/
theorem round_heat_displacement_decompose (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f) {y : Amb n}
    (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
    (∫ x, kernel n r y x * (f x - f y)^2 ∂round n) =
      heatApply (kernel n) r (fun x => f x^2) y -
        heatApply (kernel n) r f y ^ 2 + (f y - heatApply (kernel n) r f y)^2 := by
  let K := kernel n r y
  have hK := (kernel_slice hn hr y).continuous
  have hIntK : Integrable K (round n) := round_integrable_of_continuous hK
  have hInt₁ : Integrable (fun x => K x * f x) (round n) :=
    round_integrable_of_continuous (hK.mul hf.continuous)
  have hInt₂ : Integrable (fun x => K x * f x^2) (round n) :=
    round_integrable_of_continuous (hK.mul (hf.continuous.pow 2))
  have hEq (x : Amb n) : K x*(f x-f y)^2 =
      K x*f x^2 - (2*f y)*(K x*f x) + f y^2*K x := by ring
  change (∫ x, K x * (f x - f y)^2 ∂round n) = _
  simp_rw [hEq]
  have hPart : Integrable (fun x => K x*f x^2 - (2*f y)*(K x*f x)) (round n) :=
    hInt₂.sub (hInt₁.const_mul (2*f y))
  rw [integral_add hPart (hIntK.const_mul (f y^2)),
    integral_sub hInt₂ (hInt₁.const_mul (2*f y)), integral_const_mul, integral_const_mul]
  have hOne : (∫ x, K x ∂round n) = 1 := (actual_heat_kernel hn).2.2.1 r hr y hy
  rw [hOne]
  simp only [heatApply, ite_eq_right hr.ne']
  change (∫ x, K x * f x^2 ∂round n) - (2*f y)*(∫ x, K x*f x ∂round n) + f y^2*1 = _
  ring

theorem round_heat_displacement_mean_coefficient (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
    (∫ y, (f y - heatApply (kernel n) t f y)^2 ∂μ) ≤
      (2/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * t^(1-β) * E := by
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let a := (1-β)/2
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have h := round_heat_displacement_mean hn hμ hf hD hβ ht htT hDensity
  change _ ≤ (Real.sqrt (2*D*E)*t^a/(1 - (2 : ℝ)^(-a)))^2 at h
  change _ ≤ (2/(1 - (2 : ℝ)^(-a))^2) * D * t^(1-β) * E
  convert h using 1
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*D*E),
    ← Real.rpow_mul_natCast ht.le, show a*(2 : ℕ) = 1-β by simp [a]]
  ring

/-- The scalar displacement bound (M.31) for the genuine heat pair law
and an arbitrary finite starting measure satisfying the stated density
bound at smaller times. Its constant depends only on the exponent. -/
theorem round_heat_displacement_trace (hn : 0 < n)
    (hμ : ∀ᵐ y ∂μ, ‖y‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D β T t : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (ht : 0 < t) (htT : t ≤ T)
    (hDensity : ∀ r > 0, r ≤ T → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      (∫ y, kernel n r y x ∂μ) ≤ D*r^(-β)) :
    let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
    (∫ y, ∫ x, kernel n t y x * (f x-f y)^2 ∂round n ∂μ) ≤
      (2 + 2/(1 - (2 : ℝ)^(-((1-β)/2)))^2) * D * t^(1-β) * E := by
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let g := fun x => ‖gradS f x‖ ^ 2
  let P := heatApply (kernel n) t
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hg : ContDiff ℝ ∞ g := by
    have he := ContDiff.inner ℝ (contDiff_gradS hf) (contDiff_gradS hf)
    simpa only [real_inner_self_eq_norm_sq] using he
  have hDensity' := integral_heat_on_supported_le hn hμ hg.continuous
    (fun x _ => sq_nonneg (‖gradS f x‖)) ht (hDensity t ht htT)
  have hMean := round_heat_displacement_mean_coefficient hn hμ hf hD hβ ht htT hDensity
  have hP := (heat_solves hn hf).2.1 t ht
  have hIntG : Integrable (P g) μ :=
    (memLp_roundSupport hμ ((heat_solves hn hg).2.1 t ht).continuous).integrable (by norm_num)
  have hIntM : Integrable (fun y => (f y - P f y)^2) μ :=
    (memLp_roundSupport hμ ((hf.continuous.sub hP.continuous).pow 2)).integrable (by norm_num)
  have hContPair : Continuous (fun p : Amb n × Amb n =>
      kernel n t p.1 p.2 * (f p.2 - f p.1)^2) :=
    ((actual_heat_kernel hn).1 t ht).continuous.mul
      (((hf.continuous.comp continuous_snd).sub (hf.continuous.comp continuous_fst)).pow 2)
  have hIntPair := supported_heat_prod_integrable hμ hContPair
  have hIntPair' : Integrable (fun y => ∫ x, kernel n t y x*(f x-f y)^2 ∂round n) μ :=
    hIntPair.integral_prod_left
  have hI : (∫ y, ∫ x, kernel n t y x*(f x-f y)^2 ∂round n ∂μ) ≤
      2*t*(∫ y, P g y ∂μ) + ∫ y, (f y - P f y)^2 ∂μ := by
    rw [← integral_const_mul, ← integral_add (hIntG.const_mul (2*t)) hIntM]
    apply integral_mono_ae hIntPair' ((hIntG.const_mul (2*t)).add hIntM)
    apply hμ.mono
    intro y hy
    change (∫ x, kernel n t y x*(f x-f y)^2 ∂round n) ≤
      2*t*P g y + (f y - P f y)^2
    rw [round_heat_displacement_decompose hn ht hf hy]
    exact add_le_add_left (round_heat_variance_upper hn ht hf hy) _
  have hPower : t^(-β)*t = t^(1-β) := by
    calc
      _ = t^(-β)*t^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht]; congr 1; ring
  apply hI.trans (add_le_add (mul_le_mul_of_nonneg_left hDensity' (by positivity)) hMean |>.trans_eq ?_)
  change 2*t*(D*t^(-β)*E) + (2/(1-(2 : ℝ)^(-((1-β)/2)))^2)*D*t^(1-β)*E = _
  rw [← hPower]
  ring

end YauGap.Recovery
