module

public import Gap.Endpoint.LogMajorantMultiplier

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

/-- The logarithmic majorant and scaled response derivatives in (P:17).
The right-hand side uses the actual round heat trace constants of the
enlarged cutoff density and its squared gradient. -/
theorem actual_round_log_majorant_multiplier (hn : 0 < n)
    {ρ p M f b Y : Amb n → ℝ} (hρ : Continuous ρ)
    (hp : ContDiff ℝ ∞ p) (hM : ContDiff ℝ ∞ M) (hf : ContDiff ℝ ∞ f) (hY : ContDiff ℝ ∞ Y)
    {s t Cmass Cgrad : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hCmass : 0 ≤ Cmass) (hCgrad : 0 ≤ Cgrad) (hMpos : ∀ x, 0 < M x)
    (hρ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hpBound : ∀ x, ‖x‖ = Real.sqrt n → |p x| ≤ 1)
    (hDom : ∀ x, ‖x‖ = Real.sqrt n → |f x| + |b x| ≤ M x)
    (hMajorant : ∀ x, ‖x‖ = Real.sqrt n → s * lapS M x ≤ ρ x * M x)
    (hSource : ∀ x, ‖x‖ = Real.sqrt n → s * lapS f x = -(ρ x * b x))
    (hMass : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ρ y * p y ^ 2) x ≤ s * Cmass)
    (hGrad : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ‖gradS p y‖ ^ 2) x ≤ Cgrad) :
    let β := 1 - Real.exp (-1)
    let N := ∫ x, t⁻¹ * Y x ^ 2 + ‖gradS Y x‖ ^ 2 ∂round n
    (∫ x, (p x * Y x) ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2 ∂round n) ≤
      (2 * (Cmass / β) + 8 * (1 + Cgrad / β)) * N ∧
    (∫ x, (p x * Y x) ^ 2 * ‖gradS f x‖ ^ 2 / M x ^ 2 ∂round n) ≤
      (18 * (Cmass / β) + 80 * (1 + Cgrad / β)) * N := by
  let β := 1 - Real.exp (-1)
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let q := p * Y
  have hq : ContDiff ℝ ∞ q := hp.mul hY
  let F := fun x => ρ x * p x ^ 2
  let G := fun x => ‖gradS p x‖ ^ 2
  let H := fun x => ‖gradS Y x‖ ^ 2
  let N := ∫ x, t⁻¹ * Y x ^ 2 + H x ∂round n
  have hF : Continuous F := hρ.mul (hp.continuous.pow 2)
  have hG : Continuous G := (contDiff_gradS hp).continuous.norm.pow 2
  have hH : Continuous H := (contDiff_gradS hY).continuous.norm.pow 2
  let hRound := isotropic_round_stress hn
  have hTm := round_positive_trace_continuous_density hn hF hY ht (mul_nonneg hs.le hCmass)
    (fun x hx => mul_nonneg (hρ₀ x hx) (sq_nonneg _)) hMass
  have hTg := round_positive_trace_continuous_density hn hG hY ht hCgrad
    (fun _ _ => sq_nonneg _) hGrad
  have hTest : (∫ x, H x ∂round n) ≤ N := by
    apply integral_mono (hRound.integrable hH)
      ((hRound.integrable ((hY.continuous.pow 2).const_mul t⁻¹)).add (hRound.integrable hH))
    intro x
    exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
  have hPoint (x : Amb n) (hx : ‖x‖ = Real.sqrt n) :
      ‖gradS q x‖ ^ 2 ≤ 2 * (G x * Y x ^ 2 + H x) := by
    have hpSq : p x ^ 2 ≤ 1 := by
      rw [← sq_abs]
      simpa using (pow_le_pow_left₀ (abs_nonneg _) (hpBound x hx) 2)
    rw [round_gradient_product hp hY]
    let U := p x • gradS Y x
    let V := Y x • gradS p x
    have huv : ‖U + V‖ ^ 2 ≤ 2 * (‖U‖ ^ 2 + ‖V‖ ^ 2) := by
      have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
      nlinarith only [hnorm, sq_nonneg (‖U‖ - ‖V‖)]
    change ‖U+V‖ ^ 2 ≤ _
    apply huv.trans
    dsimp only [U,V,G,H]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hPhi := mul_le_mul_of_nonneg_right hpSq (sq_nonneg ‖gradS Y x‖)
    nlinarith only [hPhi]
  have hDerivative := integral_mono_ae
    (hRound.integrable ((contDiff_gradS hq).continuous.norm.pow 2))
    (hRound.integrable (((hG.mul (hY.continuous.pow 2)).add hH).const_mul 2))
    ((round_support n).mono hPoint)
  change (∫ x, ‖gradS q x‖ ^ 2 ∂round n) ≤
    ∫ x, 2 * (G x * Y x ^ 2 + H x) ∂round n at hDerivative
  have hInt : Integrable (fun x => G x * Y x ^ 2) (round n) :=
    hRound.integrable (hG.mul (hY.continuous.pow 2))
  rw [integral_const_mul, integral_add hInt (hRound.integrable hH)] at hDerivative
  have hDeriv : (∫ x, ‖gradS q x‖ ^ 2 ∂round n) ≤ 2 * (1 + Cgrad / β) * N := by
    refine hDerivative.trans ((mul_le_mul_of_nonneg_left (add_le_add hTg hTest)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_)
    change 2 * (Cgrad / β * N + N) = _
    ring
  have hMassCut : (∫ x, ρ x * q x ^ 2 / s ∂round n) ≤ Cmass / β * N := by
    have hQ : (∫ x, ρ x * q x ^ 2 / s ∂round n) =
        s⁻¹ * ∫ x, F x * Y x ^ 2 ∂round n := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [q, F, Pi.mul_apply, div_eq_mul_inv, mul_pow]
      ring
    rw [hQ]
    refine (mul_le_mul_of_nonneg_left hTm (inv_nonneg.mpr hs.le)).trans_eq ?_
    change s⁻¹ * (s * Cmass / β * N) = _
    field_simp [hs.ne', hβ.ne']
  have hLog := round_majorant_log_gradient hn hs hM hq hρ hMpos hMajorant
  have hResp := round_majorant_response_gradient hn hs hM hq hρ hf hMpos hρ₀ hDom hSource
  let L := ∫ x, q x ^ 2 * ‖gradS M x‖ ^ 2 / M x ^ 2 ∂round n
  let R := ∫ x, q x ^ 2 * ‖gradS f x‖ ^ 2 / M x ^ 2 ∂round n
  let U := Cmass / β * N
  let V := (1 + Cgrad / β) * N
  change L ≤ 2 * (∫ x, ρ x * q x^2 / s ∂round n) + 4 * ∫ x, ‖gradS q x‖^2 ∂round n at hLog
  change R ≤ 2 * (∫ x, ρ x * q x^2 / s ∂round n) +
    8 * (∫ x, ‖gradS q x‖^2 ∂round n) + 8*L at hResp
  change (∫ x, ρ x * q x^2 / s ∂round n) ≤ U at hMassCut
  have hDeriv' : (∫ x, ‖gradS q x‖^2 ∂round n) ≤ 2*V := hDeriv.trans_eq (by unfold V; ring)
  have hLog' : L ≤ 2*U + 8*V := by linarith only [hLog,hMassCut,hDeriv']
  have hResp' : R ≤ 18*U + 80*V := by linarith only [hResp,hLog',hMassCut,hDeriv']
  change L ≤ (2*(Cmass/β)+8*(1+Cgrad/β))*N ∧ R ≤ (18*(Cmass/β)+80*(1+Cgrad/β))*N
  exact ⟨hLog'.trans_eq (by unfold U V; ring), hResp'.trans_eq (by unfold U V; ring)⟩

end YauGap.Endpoint
