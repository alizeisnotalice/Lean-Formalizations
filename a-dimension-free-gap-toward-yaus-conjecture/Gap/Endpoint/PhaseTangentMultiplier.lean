module

public import Gap.Endpoint.TangentMultiplier
public import Gap.Moving.RoundChain

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory Moving Geometry InnerProductSpace
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- A real phase component with bounded value and derivative, including
sine and cosine. The upper bound on the majorant is used only where
the cutoff is nonzero. -/
theorem round_phase_gradient_multiplier_pointwise
    {p f M : Amb n → ℝ} (hp : ContDiff ℝ ∞ p) (hf : ContDiff ℝ ∞ f)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc₀ : ∀ v, |c v| ≤ 1) (hc₁ : ∀ v, |deriv c v| ≤ 1)
    {k B : ℝ} {x : Amb n} (hM : 0 < M x)
    (hCap : p x ≠ 0 → M x ≤ B) :
    let m := fun y => p y * c (k*f y)
    ‖gradS m x‖^2 ≤
      2*‖gradS p x‖^2 + 2*k^2*B^2*(p x^2*‖gradS f x‖^2/M x^2) := by
  let fₖ : Amb n → ℝ := k • f
  let φ := c ∘ fₖ
  have hfₖ : ContDiff ℝ ∞ fₖ := hf.const_smul k
  have hφ : ContDiff ℝ ∞ φ := hc.comp hfₖ
  change ‖gradS (p * φ) x‖^2 ≤ _
  rw [round_gradient_product hp hφ]
  have hD : gradS φ x = (deriv c (k*f x)*k) • gradS f x := by
    unfold φ
    rw [round_gradient_chain (hfₖ.differentiable (by simp)) (hc.differentiable (by simp))]
    change deriv c (fₖ x) • gradS fₖ x = _
    rw [show gradS fₖ = k • gradS f from gradS_smul k hf, Pi.smul_apply,smul_smul]
    rfl
  change ‖p x • gradS φ x + φ x • gradS p x‖^2 ≤ _
  rw [hD,smul_smul]
  let U := (p x * (deriv c (k*f x)*k)) • gradS f x
  let V := φ x • gradS p x
  have hT := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le U V) 2
  have hCV : (φ x)^2 ≤ 1 := by
    change (c (k*f x))^2 ≤ 1
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc₀ (k*f x)) 2
  have hV : ‖V‖^2 ≤ ‖gradS p x‖^2 := by
    simp only [V,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) hCV
  have hCU : (deriv c (k*f x))^2 ≤ 1 := by
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hc₁ (k*f x)) 2
  have hU : ‖U‖^2 ≤ k^2*B^2*(p x^2*‖gradS f x‖^2/M x^2) := by
    by_cases hp0 : p x = 0
    · simp [U,hp0]
    have hB : M x ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hM.le (hCap hp0) 2
    have hMul : 0 ≤ p x^2*k^2*‖gradS f x‖^2 := by positivity
    have hCU' := mul_le_mul_of_nonneg_left hCU hMul
    have hCap' := mul_le_mul_of_nonneg_left hB hMul
    simp only [U,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    calc
      _ ≤ (k^2*B^2*(p x^2*‖gradS f x‖^2))/(M x^2) := by
        apply (le_div_iff₀ (sq_pos_of_pos hM)).2
        nlinarith only [mul_le_mul_of_nonneg_right hCU' (sq_nonneg (M x)), hCap']
      _ = _ := by
        simp only [div_eq_mul_inv]
        ring
  change ‖U+V‖^2 ≤ _
  nlinarith only [hT,hU,hV,sq_nonneg (‖U‖-‖V‖)]

/-- Real phase multipliers in (P:17), from the actual scalar
majorant and cutoff heat-trace inputs. The dependence on the fixed
frequency is only the explicit (k²) in the multiplier constant. -/
theorem actual_round_phase_tangent_multiplier (hn : 0 < n)
    {ρ p M f b : Amb n → ℝ} (hρ : Continuous ρ)
    (hp : ContDiff ℝ ∞ p) (hM : ContDiff ℝ ∞ M) (hf : ContDiff ℝ ∞ f)
    {s t Cmass Cgrad : ℝ} (hs : 0 < s) (ht : 0 < t) (ht₁ : t ≤ 1)
    (hCmass : 0 ≤ Cmass) (hCgrad : 0 ≤ Cgrad) (hMpos : ∀ x, 0 < M x)
    (hρ₀ : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ ρ x)
    (hpBound : ∀ x, ‖x‖ = Real.sqrt n → |p x| ≤ 1)
    (hDom : ∀ x, ‖x‖ = Real.sqrt n → |f x| + |b x| ≤ M x)
    (hMajorant : ∀ x, ‖x‖ = Real.sqrt n → s * lapS M x ≤ ρ x * M x)
    (hSource : ∀ x, ‖x‖ = Real.sqrt n → s * lapS f x = -(ρ x * b x))
    (hMass : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ρ y * p y ^ 2) x ≤ s * Cmass)
    (hGrad : ∀ x, ‖x‖ = Real.sqrt n → roundHeatPrimitive n t (fun y => ‖gradS p y‖ ^ 2) x ≤ Cgrad)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc₀ : ∀ v, |c v| ≤ 1) (hc₁ : ∀ v, |deriv c v| ≤ 1)
    {k B : ℝ} (hCap : ∀ x, ‖x‖ = Real.sqrt n → p x ≠ 0 → M x ≤ B)
    {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) :
    let m := fun y => p y * c (k * f y)
    let β := 1 - Real.exp (-1)
    let Cphase := 18 * (Cmass/β) + 80 * (1 + Cgrad/β)
    (∫ x, ‖gradS m x‖^2*‖Y x‖^2 ∂round n) ≤
      6*(Cgrad/β + k^2*B^2*Cphase) * roundFieldCost n t Y := by
  let m := fun y => p y * c (k*f y)
  let β := 1 - Real.exp (-1)
  let Cphase := 18 * (Cmass/β) + 80 * (1 + Cgrad/β)
  let K := 2*(Cgrad/β + k^2*B^2*Cphase)
  have hβ : 0 < β := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hK : 0 ≤ K := by dsimp only [K,Cphase]; positivity
  let P := fun x => ‖gradS p x‖^2
  let R := fun x => p x^2*‖gradS f x‖^2/M x^2
  have hm : ContDiff ℝ ∞ m := hp.mul (hc.comp (hf.const_smul k))
  have hPc : Continuous P := (contDiff_gradS hp).continuous.norm.pow 2
  have hRc : Continuous R := ((hp.continuous.pow 2).mul ((contDiff_gradS hf).continuous.norm.pow 2)).div
    (hM.continuous.pow 2) (fun x => pow_ne_zero _ (hMpos x).ne')
  have hmc := (contDiff_gradS hm).continuous.norm.pow 2
  let hRound := isotropic_round_stress hn
  have hScalar (q : Amb n → ℝ) (hq : ContDiff ℝ ∞ q) :
      (∫ x, ‖gradS m x‖^2*q x^2 ∂round n) ≤ K * ∫ x, t⁻¹*q x^2+‖gradS q x‖^2 ∂round n := by
    let N := ∫ x, t⁻¹*q x^2+‖gradS q x‖^2 ∂round n
    have hPg := round_positive_trace_continuous_density hn hPc hq ht hCgrad
      (fun _ _ => sq_nonneg _) hGrad
    have hRf := (actual_round_log_majorant_multiplier hn hρ hp hM hf hq hs ht hCmass hCgrad hMpos
      hρ₀ hpBound hDom hMajorant hSource hMass hGrad).2
    have hiR : Integrable (fun x => R x*q x^2) (round n) :=
      hRound.integrable (hRc.mul (hq.continuous.pow 2))
    have hiP : Integrable (fun x => P x*q x^2) (round n) :=
      hRound.integrable (hPc.mul (hq.continuous.pow 2))
    have hiM : Integrable (fun x => ‖gradS m x‖^2*q x^2) (round n) :=
      hRound.integrable (hmc.mul (hq.continuous.pow 2))
    have hBound := integral_mono_ae hiM ((hiP.const_mul 2).add (hiR.const_mul (2*k^2*B^2))) (by
      filter_upwards [round_support n] with x hx
      have hPoint := mul_le_mul_of_nonneg_right
        (round_phase_gradient_multiplier_pointwise hp hf hc hc₀ hc₁ (k := k) (hMpos x) (hCap x hx))
        (sq_nonneg (q x))
      change ‖gradS m x‖^2*q x^2 ≤ 2*(P x*q x^2)+2*k^2*B^2*(R x*q x^2)
      exact hPoint.trans_eq (by change (2*P x+2*k^2*B^2*R x)*q x^2 = _; ring))
    change (∫ x, ‖gradS m x‖^2*q x^2 ∂round n) ≤
      ∫ x, 2*(P x*q x^2)+2*k^2*B^2*(R x*q x^2) ∂round n at hBound
    rw [integral_add (hiP.const_mul 2) (hiR.const_mul (2*k^2*B^2)),integral_const_mul,integral_const_mul] at hBound
    have hR : (∫ x, R x*q x^2 ∂round n) ≤ Cphase*N := by
      refine (le_of_eq (show _ = ∫ x, (p x*q x)^2*‖gradS f x‖^2/M x^2 ∂round n from ?_)).trans hRf
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change R x*q x^2 = (p x*q x)^2*‖gradS f x‖^2/M x^2
        unfold R
        simp only [div_eq_mul_inv]
        ring
    refine hBound.trans ((add_le_add (mul_le_mul_of_nonneg_left hPg (by norm_num))
      (mul_le_mul_of_nonneg_left hR (by positivity))).trans_eq ?_)
    change 2*(Cgrad/β*N)+2*k^2*B^2*(Cphase*N) = K*N
    unfold K
    ring
  refine (round_scalar_multiplier_to_tangent hn ht ht₁ hK hmc hScalar hY hTan).trans_eq ?_
  unfold K
  ring

end YauGap.Endpoint
