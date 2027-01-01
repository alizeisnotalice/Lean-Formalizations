module

public import Gap.Recovery.DisplacementMoment
public import Gap.Recovery.PositiveTraceLength

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat Endpoint Moving
open scoped ContDiff InnerProductSpace Topology

variable {n : ℕ} {μ : Measure (Amb n)} [IsFiniteMeasure μ]

/-- Scalar trace at the reference scale of the forward density estimate
from (M.6). The starting law is an actual finite measure on the sphere. -/
theorem short_heat_density_scalar_trace (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (n : ℝ)) {f : Amb n → ℝ} (hf : ContDiff ℝ ∞ f)
    {D β r : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (hr : 0 < r)
    (hDensity : ∀ t > 0, t ≤ r → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n t x y ∂μ) ≤ D*t^(-β)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2
    (∫ x, f x^2 ∂μ) ≤
      C*D*r^(1-β)*(∫ x, r⁻¹*f x^2 + ‖gradS f x‖^2 ∂round n) := by
  let R := 2/(1-(2 : ℝ)^(-((1-β)/2)))^2
  let C := 2+2*R
  let E := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let L := ∫ x, f x ^ 2 ∂round n
  let P := heatApply (kernel n) r
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hR : 0 ≤ R := by positivity
  have hRef := round_heat_displacement_mean_coefficient hn hμ hf hD hβ hr le_rfl hDensity
  have hP := (heat_solves hn hf).2.1 r hr
  have hFInt : Integrable (fun x => f x^2) μ :=
    (memLp_roundSupport hμ (hf.continuous.pow 2)).integrable (by norm_num)
  have hPInt : Integrable (fun x => P f x^2) μ :=
    (memLp_roundSupport hμ (hP.continuous.pow 2)).integrable (by norm_num)
  have hDInt : Integrable (fun x => (f x - P f x)^2) μ :=
    (memLp_roundSupport hμ ((hf.continuous.sub hP.continuous).pow 2)).integrable (by norm_num)
  have hJ : (∫ x, P f x^2 ∂μ) ≤ D*r^(-β)*L := by
    have hF₂ := (heat_solves hn (hf.pow 2)).2.1 r hr
    have hBound := integral_mono_ae hPInt
      ((memLp_roundSupport hμ hF₂.continuous).integrable (by norm_num))
      (hμ.mono fun x hx => round_heat_jensen_square hn hr hf.continuous hx)
    exact hBound.trans (integral_heat_on_supported_le hn hμ (hf.continuous.pow 2)
      (fun x _ => sq_nonneg (f x)) hr (hDensity r hr le_rfl))
  have hJ' : (∫ x, f x^2 ∂μ) ≤ 2*(∫ x, (f x-P f x)^2 ∂μ)+2*(∫ x, P f x^2 ∂μ) := by
    rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (hDInt.const_mul 2) (hPInt.const_mul 2)]
    apply integral_mono hFInt ((hDInt.const_mul 2).add (hPInt.const_mul 2))
    intro x
    change f x^2 ≤ 2*(f x-P f x)^2+2*P f x^2
    nlinarith only [sq_nonneg (f x-2*P f x)]
  have hPower : r^(1-β)*r⁻¹ = r^(-β) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hr]
    congr 1
    ring
  have hi₁ : Integrable (fun x => r⁻¹*f x^2) (round n) :=
    (round_integrable_of_continuous (hf.continuous.pow 2)).const_mul _
  have hi₂ : Integrable (fun x => ‖gradS f x‖^2) (round n) :=
    round_integrable_of_continuous ((contDiff_gradS hf).continuous.norm.pow 2)
  dsimp only
  rw [show (2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2) = C by dsimp [C,R]; ring,
    integral_add hi₁ hi₂, integral_const_mul]
  change _ ≤ C*D*r^(1-β)*(r⁻¹*L+E)
  have hSomeE : 0 ≤ D*r^(1-β)*E := by positivity
  have hSomeL : 0 ≤ R*D*r^(-β)*L := by positivity
  have hRHS : C*D*r^(1-β)*(r⁻¹*L+E) = (2+2*R)*D*r^(-β)*L+(2+2*R)*D*r^(1-β)*E := by
    have he : C*D*r^(1-β)*(r⁻¹*L+E) = C*D*(r^(1-β)*r⁻¹)*L + C*D*r^(1-β)*E := by ring
    rw [he,hPower]
  rw [hRHS]
  change (∫ x, (f x-P f x)^2 ∂μ) ≤ R*D*r^(1-β)*E at hRef
  linarith only [hJ', hJ,hRef,hSomeE,hSomeL]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Trace of the length of a smooth section with a metric covariant
derivative. The norm on the derivative here is its operator norm. -/
theorem short_heat_density_length_trace (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (n : ℝ))
    {Y : Amb n → V} (hY : ContDiff ℝ ∞ Y)
    (L : Amb n → Amb n →L[ℝ] V) (hL : Continuous L)
    (hMetric : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ v : Amb n,
      ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, L x v⟫_ℝ)
    {D β r : ℝ} (hD : 0 ≤ D) (hβ : β < 1) (hr : 0 < r)
    (hDensity : ∀ t > 0, t ≤ r → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n t x y ∂μ) ≤ D*t^(-β)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2
    (∫ x, ‖Y x‖^2 ∂μ) ≤
      C*D*r^(1-β)*(∫ x, r⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n) := by
  let C := 2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2
  let B := C*D*r^(1-β)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by positivity
  have hBase : Integrable (fun x => r⁻¹*‖Y x‖^2 + ‖L x‖^2) (round n) :=
    round_integrable_of_continuous (((hY.continuous.norm.pow 2).const_mul r⁻¹).add (hL.norm.pow 2))
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (B*r⁻¹+1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  let f := regularizedLength ε Y
  have hf := regularizedLength_smooth hε hY
  have hLower : (∫ x, ‖Y x‖^2 ∂μ) ≤ ∫ x, f x^2 ∂μ := by
    apply integral_mono
      ((memLp_roundSupport hμ (hY.continuous.norm.pow 2)).integrable (by norm_num))
      ((memLp_roundSupport hμ (hf.continuous.pow 2)).integrable (by norm_num))
    intro x
    change ‖Y x‖^2 ≤ f x^2
    rw [show f x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
    exact le_add_of_nonneg_right hε.le
  have hGrad : (∫ x, r⁻¹*f x^2 + ‖gradS f x‖^2 ∂round n) ≤
      (∫ x, r⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n) + r⁻¹*ε := by
    have hConst : (∫ _ : Amb n, r⁻¹*ε ∂round n) = r⁻¹*ε := by simp
    rw [← hConst, ← integral_add hBase (integrable_const _)]
    apply integral_mono_ae
    · exact round_integrable_of_continuous (((hf.continuous.pow 2).const_mul r⁻¹).add
        ((contDiff_gradS hf).continuous.norm.pow 2))
    · exact hBase.add (integrable_const _)
    · apply (round_support n).mono
      intro x hx
      change r⁻¹*f x^2 + ‖gradS f x‖^2 ≤ r⁻¹*‖Y x‖^2 + ‖L x‖^2 + r⁻¹*ε
      have hLocal := regularizedLength_gradS_bound hε hY (L x) (hMetric x hx)
      have hNorm : ‖gradS f x‖^2 ≤ ‖L x‖^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hLocal _
      rw [show f x^2 = ‖Y x‖^2+ε from regularizedLength_sq hε.le Y x]
      linarith only [hNorm]
  have h₁ := short_heat_density_scalar_trace hn hμ hf hD hβ hr hDensity
  have hMain := hLower.trans (h₁.trans (mul_le_mul_of_nonneg_left hGrad hB))
  have hErr : B*r⁻¹*ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (show 0 < B*r⁻¹+1 by positivity)]
    nlinarith only [hδ]
  change _ ≤ B * ((∫ x, r⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n) + r⁻¹*ε) at hMain
  change _ ≤ B*(∫ x, r⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n)+δ
  linarith only [hMain,hErr]

/-- The scaled trace implication (M.6) → (M.7) on the actual spherical heat
kernel, using the common short-time exponent 51/100. -/
theorem common_restricted_trace (hn : 0 < n)
    (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt (n : ℝ))
    {Y : Amb n → V} (hY : ContDiff ℝ ∞ Y)
    (L : Amb n → Amb n →L[ℝ] V) (hL : Continuous L)
    (hMetric : ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ v : Amb n,
      ⟪Y x, fderiv ℝ Y x (proj x v)⟫_ℝ = ⟪Y x, L x v⟫_ℝ)
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, kernel n l x y ∂μ) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    let C := 2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2
    (∫ x, ‖Y x‖^2 ∂μ) ≤
      C*D*s*h^(49/100 : ℝ)*(∫ x, (h*t)⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n) := by
  let β : ℝ := 51/100
  let b : ℝ := 1-β
  let r := h*t
  let D' := D*s*t^(-b)
  have hr : 0 < r := mul_pos hh ht
  have hrt : r ≤ t := by
    dsimp [r]
    exact mul_le_of_le_one_left ht.le hh₁
  have hD' : 0 ≤ D' := by positivity
  have hDensity' (l : ℝ) (hl : 0 < l) (hlr : l ≤ r) (y : Amb n) (hy : ‖y‖ = Real.sqrt (n : ℝ)) :
      (∫ x, kernel n l x y ∂μ) ≤ D'*l^(-β) := by
    have hb : t^β = t^(-b)*t := by
      calc
        _ = t^(-b+1) := by congr 1; dsimp [b]; ring
        _ = t^(-b)*t := by rw [Real.rpow_add ht,Real.rpow_one]
    have he : D*(s/t)*(t/l)^β = D'*l^(-β) := by
      rw [Real.div_rpow ht.le hl.le,hb,Real.rpow_neg hl.le]
      dsimp [D']
      field_simp
    rw [← he]
    exact hDensity l hl (hlr.trans hrt) y hy
  have hEst := short_heat_density_length_trace hn hμ hY L hL hMetric hD'
    (by norm_num [β]) hr hDensity'
  have hPow : D'*r^b = D*s*h^b := by
    dsimp [D',r]
    rw [Real.mul_rpow hh.le ht.le]
    have ht' : t^(-b)*t^b = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
    calc
      _ = D*s*h^b*(t^(-b)*t^b) := by ring
      _ = _ := by rw [ht',mul_one]
  have hC : (1-β)/2 = (49/200 : ℝ) := by norm_num [β]
  change _ ≤ (2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2) * D'*r^b *
    (∫ x, r⁻¹*‖Y x‖^2 + ‖L x‖^2 ∂round n) at hEst
  rw [mul_assoc (2 + 4/(1-(2 : ℝ)^(-((1-β)/2)))^2),hPow,hC] at hEst
  have hb : b = (49/100 : ℝ) := by norm_num [b,β]
  rw [hb] at hEst
  simpa only [r,mul_assoc] using hEst

end YauGap.Recovery
