module

public import Gap.Recovery.PositiveChargeDual
public import Gap.Endpoint.ActualRoundHeat
public import Gap.Geometry.RoundGreen
public import Gap.Angular.LocalCaccioppoli

/-! # Positive Poisson source and the first-order multiplier estimate -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Selection Heat InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The genuine positive Poisson perturbation yields the multiplier
estimate of (M:39) on scalar sphere tests. The proof keeps the same
single-time positive majorant and uses the actual round Green formula. -/
theorem round_perturbation_gradient_multiplier (hn : 0 < n)
    {ρ V K U Y : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : Continuous V) (hK : Continuous K) (hU : ContDiff ℝ ∞ U) (hY : ContDiff ℝ ∞ Y)
    {s l q : ℝ} (hs : 0 < s) (hl : 0 < l) (hq : 0 ≤ q)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hKU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ K x ∧ K x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x) :
    (∫ x,Y x^2*‖gradS U x‖^2 ∂round n) ≤
      (16+8/(1-Real.exp (-1)))*q^2*(∫ x,l⁻¹*Y x^2+‖gradS Y x‖^2 ∂round n) := by
  let W := fun x => U x*(Y x*Y x)
  let J := fun x => Y x^2*‖gradS U x‖^2
  let G := fun x => ‖gradS Y x‖^2
  let F := fun x => (ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x)*W x
  let P := fun x => ρ x*(Y x^2*V x)
  have hW : ContDiff ℝ ∞ W := hU.mul (hY.mul hY)
  have hGreen := round_green hn hU hW
  have hWE (x : Amb n) :
      ⟪gradS U x,gradS W x⟫_ℝ =
        J x+2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ := by
    change ⟪gradS U x,gradS (U*(Y*Y)) x⟫_ℝ = _
    have hYY : ContDiff ℝ ∞ (Y*Y) := hY.mul hY
    rw [gradS_product_apply hU hYY x,gradS_product_apply hY hY x,smul_add,
      inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq]
    dsimp only [J,Pi.mul_apply]
    ring
  have hVol := isotropic_round_stress hn
  have hi (r : ℝ) : Integrable (fun x => r*J x) (round n) :=
    (hVol.integrable ((hY.continuous.pow 2).mul ((contDiff_gradS hU).continuous.norm.pow 2))).const_mul r
  have hk : Integrable (fun x => 2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ) (round n) :=
    hVol.integrable ((((hU.continuous.const_mul 2).mul hY.continuous).mul
      ((contDiff_gradS hU).continuous.inner (contDiff_gradS hY).continuous)))
  have hg : Integrable G (round n) := hVol.integrable ((contDiff_gradS hY).continuous.norm.pow 2)
  have hPint : Integrable P (round n) := hVol.integrable (h.1.continuous.mul ((hY.continuous.pow 2).mul hV))
  have hF : (∫ x,F x ∂round n) =
      s*((∫ x,J x ∂round n)+(∫ x,2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ ∂round n)) := by
    have hJ : Integrable J (round n) :=
      hVol.integrable ((hY.continuous.pow 2).mul ((contDiff_gradS hU).continuous.norm.pow 2))
    rw [← integral_add hJ hk]
    simp_rw [← hWE]
    rw [hGreen,← integral_neg,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [round_support n] with x hx
    change F x = s*(-(W x*lapS U x))
    unfold F
    rw [← hP x hx]
    ring
  have hFi : Integrable F (round n) := by
    have hJ : Integrable (fun x => s*(-(W x*lapS U x))) (round n) :=
      (hVol.integrable ((hW.continuous.mul (contDiff_lapS hU).continuous).neg)).const_mul s
    exact hJ.congr ((round_support n).mono fun x hx => by
      change _ = (ρ x*K x - heatApply (kernel n) l (fun y => ρ y*K y) x)*W x
      rw [← hP x hx]
      ring)
  have hUpper : (∫ x,F x ∂round n) ≤ 4*q*(∫ x,P x ∂round n) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hFi (hPint.const_mul _)
    filter_upwards [round_support n] with x hx
    obtain ⟨hK₀,hKV,hU₀,hUq⟩ := hKU x hx
    have hρ := (h.2.2.2 x hx).1.le
    have hW₀ : 0 ≤ W x := by dsimp [W]; exact mul_nonneg hU₀ (mul_self_nonneg _)
    have hHeat : 0 ≤ heatApply (kernel n) l (fun y => ρ y*K y) x := by
      have hb := Endpoint.round_heat_apply_mono hn hl.le continuous_const (h.1.continuous.mul hK)
        (fun y hy => mul_nonneg (h.2.2.2 y hy).1.le (hKU y hy).1) hx
      rwa [Endpoint.round_heat_apply_const hn hl.le hx] at hb
    calc
      F x ≤ ρ x*K x*W x := mul_le_mul_of_nonneg_right (sub_le_self _ hHeat) hW₀
      _ = (ρ x*Y x^2)*(K x*U x) := by dsimp only [W]; ring
      _ ≤ (ρ x*Y x^2)*((2*V x)*(2*q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hKV hUq hU₀ (mul_nonneg (by norm_num) (hVpos x hx))) (mul_nonneg hρ (sq_nonneg _))
      _ = _ := by dsimp only [P]; ring
  have hCross : -(∫ x,2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ ∂round n) ≤
      (1/2)*(∫ x,J x ∂round n)+8*q^2*(∫ x,G x ∂round n) := by
    rw [← integral_neg,← integral_const_mul,← integral_const_mul,← integral_add (hi _) (hg.const_mul _)]
    apply integral_mono_ae hk.neg ((hi _).add (hg.const_mul _))
    filter_upwards [round_support n] with x hx
    have hU₀ := (hKU x hx).2.2.1
    have hUq := (hKU x hx).2.2.2
    let a := |Y x| * ‖gradS U x‖
    let b := ‖gradS Y x‖
    have hA : 0 ≤ a := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hB : 0 ≤ b := norm_nonneg _
    have hAsq : a^2 = J x := by simp [a,J,mul_pow]
    have hBsq : b^2 = G x := rfl
    have hBound : -(2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ) ≤ 4*q*a*b := by
      calc
        _ ≤ |2*U x*Y x*⟪gradS U x,gradS Y x⟫_ℝ| := neg_le_abs _
        _ = (2*U x) * |Y x| * |⟪gradS U x,gradS Y x⟫_ℝ| := by
          rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*U x)]
        _ ≤ (2*U x) * |Y x| * (‖gradS U x‖*‖gradS Y x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ = (2*U x)*(a*b) := by dsimp only [a,b]; ring
        _ ≤ (4*q)*(a*b) := mul_le_mul_of_nonneg_right (by linarith only [hUq]) (mul_nonneg hA hB)
        _ = _ := by ring
    change _ ≤ (1/2)*J x+8*q^2*G x
    have hYoung : 4*q*a*b ≤ (1/2)*a^2+8*q^2*b^2 := by
      nlinarith only [sq_nonneg (a-4*q*b)]
    exact hBound.trans (by rwa [hAsq,hBsq] at hYoung)
  let N := ∫ x,l⁻¹*Y x^2+G x ∂round n
  have hGle : (∫ x,G x ∂round n) ≤ N := by
    have hi : Integrable (fun x => l⁻¹*Y x^2) (round n) :=
      (hVol.integrable (hY.continuous.pow 2)).const_mul _
    change _ ≤ ∫ x,l⁻¹*Y x^2+G x ∂round n
    rw [integral_add hi hg]
    have hp : 0 ≤ ∫ x,l⁻¹*Y x^2 ∂round n := integral_nonneg fun _ => by positivity
    linarith only [hp]
  have hJle : (∫ x,J x ∂round n) ≤ (8*q/s)*(∫ x,P x ∂round n)+16*q^2*(∫ x,G x ∂round n) := by
    have he := hF.symm.trans_le hUpper
    have hh := mul_le_mul_of_nonneg_left hCross hs.le
    have hsmall : s*(∫ x,J x ∂round n) ≤ 8*q*(∫ x,P x ∂round n)+s*(16*q^2*(∫ x,G x ∂round n)) := by
      linarith only [he,hh]
    apply le_of_mul_le_mul_left _ hs
    calc
      _ ≤ _ := hsmall
      _ = _ := by field_simp [hs.ne']
  have hTrace : (∫ x,P x ∂round n) ≤ s*q/(1-Real.exp (-1))*N := by
    rw [← weighted_integral_eq_mul h]
    exact actual_round_weighted_positive_trace hn h.1.continuous hV hY hl (mul_nonneg hs.le hq)
      ((round_support n).mono fun x hx => (h.2.2.2 x hx).1.le) ((round_support n).mono hVpos) hFirst
  change (∫ x,J x ∂round n) ≤ (16+8/(1-Real.exp (-1)))*q^2*N
  refine hJle.trans ((add_le_add (mul_le_mul_of_nonneg_left hTrace (by positivity))
    (mul_le_mul_of_nonneg_left hGle (by positivity))).trans_eq ?_)
  field_simp [hs.ne',show 1-Real.exp (-1) ≠ 0 from
    sub_ne_zero.mpr ((Real.exp_lt_one_iff.mpr (by norm_num)).ne')]
  ring

end YauGap.Recovery
