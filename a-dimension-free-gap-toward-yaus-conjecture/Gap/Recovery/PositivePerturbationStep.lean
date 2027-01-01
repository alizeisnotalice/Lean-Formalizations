module

public import Gap.Recovery.PerturbationDualBudgets
public import Gap.Recovery.PerturbationEnergyCross
public import Gap.Recovery.SingleTimeAngular
public import Gap.Recovery.PositiveAngularKernel

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter Set MeasureTheory Geometry Heat Endpoint Selection Moving InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The smooth Picard-step angular bound of (M:39) with its sole successive
potential error left explicit. Both derivative budgets are the actual
curl and divergence of the original positive charge. -/
theorem actual_positive_angular_bound_step (hn : 2 ≤ n)
    {ρ V U W Q : Amb n → ℝ} {A : Amb n → End n} (h : SmoothPair ρ A)
    (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U) (hW : ContDiff ℝ ∞ W) (hQ : Continuous Q)
    {s l q κ E H : ℝ} (hs : 0 < s) (hl : 0 < l) (hl₁ : l ≤ 1) (hq : 0 ≤ q)
    (hκ : 0 < κ) (hκq : κ*q ≤ 1/2) (hE : 0 ≤ E) (hH : 0 ≤ H)
    (hVpos : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ V x)
    (hQU : ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ Q x ∧ Q x ≤ 2*V x ∧ 0 ≤ U x ∧ U x ≤ 2*q)
    (hFirst : ∀ᵐ x ∂round n, (∫ t in 0..l, heatApply (kernel n) t (fun y => ρ y*V y) x) ≤ s*q)
    (hP : ∀ x, ‖x‖ = Real.sqrt n →
      -s*lapS U x = ρ x*Q x - heatApply (kernel n) l (fun y => ρ y*Q y) x)
    (hRep : ∀ x, ‖x‖ = Real.sqrt n → W x = s⁻¹*Endpoint.roundHeatPrimitive n l
      (fun y => ρ y*((1+κ*U y)*V y)) x)
    (hRatio : Integrable (fun x => ⟪A x (gradS V x),gradS V x⟫_ℝ/V x) (weighted ρ))
    (hDiv : ∀ Y : Amb n → Amb n, ContDiff ℝ ∞ Y →
      (∀ x, ‖x‖ = Real.sqrt n → ⟪Y x,x⟫_ℝ = 0) →
      (roundVectorPair n (chargeCurrent ρ A V) Y)^2 ≤
        E*(∫ x,l⁻¹*‖Y x‖^2+hsSq (covD Y x) ∂round n))
    (hCurl : ∀ Y : Amb n → RankThree n, ContDiff ℝ ∞ Y → TangentRankThree Y →
      (roundRankThreePair n (roundCurlRankThree (normalChargeTensor ρ A V)) Y)^2 ≤
        H*(∫ x,l⁻¹*‖Y x‖^2+rankThreeGradientSq Y x ∂round n)) :
    let K := fun x => (1+κ*U x)*V x
    let T := ∫ x,V x*⟪A x (gradS U x),gradS U x⟫_ℝ ∂weighted ρ
    let g := 1-Real.exp (-1)
    let c := 16+8/g
    s⁻¹*chargeAngularAt (by omega : 0 < n) (Real.toNNReal l) ρ A V ≤
      s⁻¹*(4*normalDefect ρ A V+24*(8+c/2)*E+12*(8+5*c)*H) +
        4*(1+180/g)*q*(∫ x,V x ∂weighted ρ) + (264/g*q*κ^2-κ)*T +
        (4/κ)*(∫ x,⟪A x (gradS V x),gradS V x⟫_ℝ/V x ∂weighted ρ) +
        2*|mixedEnergy (weighted ρ) A K (W-U)| := by
  intro K T g c
  have hn₀ : 0 < n := by omega
  let a := fun x => 1+κ*U x
  let τ := weighted ρ
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  let M := ∫ x,V x ∂τ
  let N := ∫ x,⟪A x (gradS V x),gradS V x⟫_ℝ/V x ∂τ
  let D := s*q/g
  have hg : 0 < g := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hU)
  have hK : ContDiff ℝ ∞ K := ha.mul hV
  have hA (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 1 ≤ a x ∧ a x ≤ 2 := by
    have h1 := mul_nonneg hκ.le (hQU x hx).2.2.1
    have h2 := mul_le_mul_of_nonneg_left (hQU x hx).2.2.2 hκ.le
    change 1 ≤ 1+κ*U x ∧ 1+κ*U x ≤ 2
    constructor <;> nlinarith only [h1,h2,hκq]
  have hKD (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : V x ≤ K x ∧ K x ≤ 2*V x := by
    change V x ≤ a x*V x ∧ a x*V x ≤ 2*V x
    exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hA x hx).1 (hVpos x hx),
      mul_le_mul_of_nonneg_right (hA x hx).2 (hVpos x hx)⟩
  have hKpos (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : 0 ≤ K x := (hVpos x hx).trans (hKD x hx).1
  have hM : 0 ≤ M := integral_nonneg_of_ae (h.2.2.1.2.1.mono hVpos)
  have hT : 0 ≤ T := integral_nonneg_of_ae (h.2.2.1.2.1.mono fun x hx =>
    mul_nonneg (hVpos x hx) ((h.2.2.2 x hx).2.1.2.2.1 _))
  have hED := actual_perturbation_div_budget hn₀ h hV hU hQ hs hl hq hκ.le hκq hE hVpos hQU hFirst hP hDiv
  have hHC := actual_perturbation_curl_budget hn₀ h hV hU hQ hs hl hl₁ hq hκ.le hκq hH hVpos hQU hFirst hP hCurl
  let E' := 2*(8+c/2)*E+2*κ^2*D*T
  let H' := 2*(8+5*c)*H+40*κ^2*D*T
  have hD : 0 ≤ D := by unfold D; positivity
  have hE' : 0 ≤ E' := by unfold E'; positivity
  have hH' : 0 ≤ H' := by unfold H'; positivity
  obtain ⟨W',hW',hW'Rep,hB⟩ := actual_singleTimeAngular_real hn h hV.continuous hK hVpos
    hs (show (0:ℝ) ≤ 2 by norm_num) hl hl₁ hq hE' hH'
    (fun x hx => by rw [abs_of_nonneg (hKpos x hx)]; exact (hKD x hx).2) hFirst hED hHC
  have hSame (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : W' x = W x :=
    (hW'Rep x hx).trans (hRep x hx).symm
  have hEeq : mixedEnergy τ A K W' = mixedEnergy τ A K W := by
    rw [mixedEnergy_eq_integral_tangent_gradients h K W',mixedEnergy_eq_integral_tangent_gradients h K W]
    apply integral_congr_ae
    exact h.2.2.1.2.1.mono fun x hx => by
      change ⟪A x (gradS K x),gradS W' x⟫_ℝ = ⟪A x (gradS K x),gradS W x⟫_ℝ
      rw [gradS_eqOn_round hn₀ hW' hW hSame hx]
  rw [hEeq] at hB
  have hSplit : mixedEnergy τ A K W = mixedEnergy τ A K U+mixedEnergy τ A K (W-U) := by
    have hI : Integrable (fun x => ⟪A x (gradS K x),gradS U x⟫_ℝ) τ :=
      (memLp_roundSupport h.2.2.1.2.1 ((h.2.1.continuous.clm_apply (contDiff_gradS hK).continuous).inner
        (contDiff_gradS hU).continuous)).integrable (by norm_num)
    have hJ : Integrable (fun x => ⟪A x (gradS K x),gradS (W-U) x⟫_ℝ) τ :=
      (memLp_roundSupport h.2.2.1.2.1 ((h.2.1.continuous.clm_apply (contDiff_gradS hK).continuous).inner
        (contDiff_gradS (hW.sub hU)).continuous)).integrable (by norm_num)
    rw [mixedEnergy_eq_integral_tangent_gradients h K W,mixedEnergy_eq_integral_tangent_gradients h K U,
      mixedEnergy_eq_integral_tangent_gradients h K (W-U),← integral_add hI hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change ⟪A x (gradS K x),gradS W x⟫_ℝ =
        ⟪A x (gradS K x),gradS U x⟫_ℝ+⟪A x (gradS K x),gradS (W-U) x⟫_ℝ
      rw [round_gradient_sub hW hU,Pi.sub_apply,inner_sub_right]
      ring
  have hCross := actual_perturbation_energy_cross hn₀ h hV hU hκ hκq hVpos (fun x hx => (hQU x hx).2.2) hRatio
  have hDef : normalDefect ρ A K ≤ 4*normalDefect ρ A V := by
    unfold normalDefect
    have hC {F : Amb n → ℝ} (hF : Continuous F) :
        Continuous (fun x => (ρ x*F x)^2*(1-hsSq (complement A x))) :=
      ((h.1.continuous.mul hF).pow 2).mul (continuous_const.sub
        (continuous_hsSq.comp (continuous_complement h.2.1.continuous)))
    rw [← integral_const_mul]
    refine integral_mono_ae ((Smoothing.round_param n).integrable (hC hK.continuous))
      (((Smoothing.round_param n).integrable (hC hV.continuous)).const_mul 4) ?_
    filter_upwards [round_support n] with x hx
    have hd := sub_nonneg.mpr (complement_hsSq_le_one hn₀ hx (h.2.2.2 x hx).2.1)
    have hp := (h.2.2.2 x hx).1.le
    have hpK := mul_nonneg hp (hKpos x hx)
    have hA := pow_le_pow_left₀ hpK (mul_le_mul_of_nonneg_left (hKD x hx).2 hp) 2
    change (ρ x*K x)^2*(1-hsSq (complement A x)) ≤ 4*((ρ x*V x)^2*(1-hsSq (complement A x)))
    exact (mul_le_mul_of_nonneg_right hA hd).trans_eq (by ring)
  have hAngle := actual_angular_abs_le_positive hn₀ h hV hK hl (C := 1) zero_le_one hKpos
    (fun x hx => by rw [abs_of_nonneg (hVpos x hx),one_mul]; exact (hKD x hx).1)
  simp only [one_pow,one_mul] at hAngle
  have hOrder := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hAngle) (inv_nonneg.mpr hs.le)
  have hDef' := mul_le_mul_of_nonneg_left hDef (inv_nonneg.mpr hs.le)
  have hRes := neg_le_abs (mixedEnergy τ A K (W-U))
  have hScaled : s⁻¹*(12*E'+6*H') = s⁻¹*(24*(8+c/2)*E+12*(8+5*c)*H)+(264/g*q*κ^2)*T := by
    dsimp only [E',H',D]
    field_simp <;> ring
  have hUpp := (le_abs_self _).trans hB
  rw [hSplit] at hUpp
  change _ ≤ s⁻¹*(normalDefect ρ A K+12*E'+6*H')+(1+180/g)*2^2*q*M at hUpp
  rw [show s⁻¹*(normalDefect ρ A K+12*E'+6*H') =
    s⁻¹*normalDefect ρ A K+s⁻¹*(12*E'+6*H') by ring,hScaled] at hUpp
  change (-2)*mixedEnergy τ A K U ≤ -κ*T+(4/κ)*N at hCross
  change _ ≤ _ + (264/g*q*κ^2-κ)*T + (4/κ)*N + 2*|mixedEnergy τ A K (W-U)|
  linarith only [hOrder,hDef',hUpp,hCross,hRes]

end YauGap.Recovery
