module

public import Gap.Selection.LocalizedHeatEnergyODE
public import Gap.Selection.PotentialPairing
public import Gap.Core.Smoothing.Parameters

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace YauGap.Selection

variable {n : ℕ}
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem round_normSq_derivative {F G : ℝ → Amb n → V}
    (hF : Continuous (Function.uncurry F)) (hG : Continuous (Function.uncurry G))
    {t : ℝ} (ht : 0 < t)
    (hD : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => F s x) (G r x) r) :
    HasDerivAt (fun r => ∫ x, ‖F r x‖^2 ∂round n)
      (2*(∫ x, ⟪F t x,G t x⟫_ℝ ∂round n)) t := by
  let Z r x := 2 * ⟪F r x,G r x⟫_ℝ
  let I := Icc (t/2) (2*t)
  let S := {x : Amb n | ‖x‖ = Real.sqrt n}
  have hI : I ∈ 𝓝 t := Icc_mem_nhds (by linarith only [ht]) (by linarith only [ht])
  have hS : IsCompact S := by
    simpa only [S,Metric.sphere,dist_zero_right] using isCompact_sphere (0 : Amb n) (Real.sqrt n)
  have hc : Continuous (Function.uncurry Z) := (hF.inner hG).const_mul _
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hc.continuousOn
  have hFs (r : ℝ) : Continuous (F r) := hF.comp (continuous_const.prodMk continuous_id)
  have hGs : Continuous (Z t) := hc.comp (continuous_const.prodMk continuous_id)
  have hTune : ∀ᵐ x ∂round n, ∀ r ∈ I, HasDerivAt (fun s => ‖F s x‖^2) (Z r x) r := by
    filter_upwards [round_support n] with x hx
    intro r hr
    have hr0 : 0 < r := (half_pos ht).trans_le hr.1
    simpa only [Z,real_inner_comm] using (hD r hr0 x hx).norm_sq
  have hBd : ∀ᵐ x ∂round n, ∀ r ∈ I, ‖Z r x‖ ≤ B :=
    (round_support n).mono fun x hx r hr => hB (r,x) ⟨hr,hx⟩
  have hDiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.of_forall fun r => ((hFs r).norm.pow 2).aestronglyMeasurable)
    ((Smoothing.round_param n).integrable ((hFs t).norm.pow 2)) hGs.aestronglyMeasurable
    hBd (integrable_const B) hTune
  exact hDiff.2.congr_deriv (integral_const_mul 2 _)

theorem round_weight_cross_bound {F : Amb n → V} {G B : Amb n → W}
    (hF : Continuous F) (hG : Continuous G) (hB : Continuous B) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hBnd : ∀ x, ‖x‖ = Real.sqrt n → ‖B x‖ ≤ Λ*‖F x‖) :
    |∫ x, ⟪G x,B x⟫_ℝ ∂round n| ≤
      Λ * Real.sqrt (∫ x, ‖F x‖^2 ∂round n) * Real.sqrt (∫ x, ‖G x‖^2 ∂round n) := by
  let aux := Smoothing.round_param n
  have hGx := aux.integrable (hG.norm.pow 2)
  have hBx := aux.integrable (hB.norm.pow 2)
  have hFx := aux.integrable (hF.norm.pow 2)
  have hComp : (∫ x,‖B x‖^2 ∂round n) ≤ Λ^2*(∫ x,‖F x‖^2 ∂round n) := by
    refine (integral_mono_ae hBx (hFx.const_mul (Λ^2)) ?_).trans_eq (integral_const_mul _ _)
    filter_upwards [round_support n] with x hx
    exact (pow_le_pow_left₀ (norm_nonneg _) (hBnd x hx) 2).trans_eq (mul_pow _ _ _)
  have h' := Real.sqrt_le_sqrt hComp
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hΛ] at h'
  exact (integral_inner_abs_le_norm_factors hGx hBx).trans
    ((mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- The two weighted integration by parts identities imply a first-order
bound. Inputs are weighted values, weighted first jets, their derivatives,
and the two Leibniz corrections. -/
theorem round_weighted_heat_jet_bound
    {U P : ℝ → Amb n → V} {V₁ Q B₀ B₁ : ℝ → Amb n → W}
    (hU : Continuous (Function.uncurry U)) (hP : Continuous (Function.uncurry P))
    (hV : Continuous (Function.uncurry V₁)) (hQ : Continuous (Function.uncurry Q))
    (hB₀ : ∀ r, Continuous (B₀ r)) (hB₁ : ∀ r, Continuous (B₁ r))
    (hDu : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => U s x) (-P r x) r)
    (hDv : ∀ r > 0, ∀ x, ‖x‖ = Real.sqrt n → HasDerivAt (fun s => V₁ s x) (-Q r x) r)
    {Λ L : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (hBnd₀ : ∀ r x, ‖x‖ = Real.sqrt n → ‖B₀ r x‖ ≤ Λ*‖U r x‖)
    (hBnd₁ : ∀ r x, ‖x‖ = Real.sqrt n → ‖B₁ r x‖ ≤ Λ*‖P r x‖)
    (hGreen₀ : ∀ r > 0, (∫ x, ⟪U r x,P r x⟫_ℝ ∂round n) =
      (∫ x, ‖V₁ r x‖^2 ∂round n) + 2*(∫ x, ⟪V₁ r x,B₀ r x⟫_ℝ ∂round n))
    (hGreen₁ : ∀ r > 0, (∫ x, ⟪V₁ r x,Q r x⟫_ℝ ∂round n) =
      (∫ x, ‖P r x‖^2 ∂round n) - 2*(∫ x, ⟪V₁ r x,B₁ r x⟫_ℝ ∂round n)) :
    (∫ x,‖U L x‖^2 ∂round n)+L*(∫ x,‖V₁ L x‖^2 ∂round n) ≤
      Real.exp (4*Λ^2*L)*(∫ x,‖U 0 x‖^2 ∂round n) := by
  let E₀ r := ∫ x, ‖U r x‖^2 ∂round n
  let E₁ r := ∫ x, ‖V₁ r x‖^2 ∂round n
  let F₀ r := -2*(∫ x, ⟪U r x,P r x⟫_ℝ ∂round n)
  let F₁ r := -2*(∫ x, ⟪V₁ r x,Q r x⟫_ℝ ∂round n)
  have hE₀ : Continuous E₀ := (Smoothing.round_param n).continuous_integral (hU.norm.pow 2)
  have hE₁ : Continuous E₁ := (Smoothing.round_param n).continuous_integral (hV.norm.pow 2)
  have hE₀p (r : ℝ) : 0 ≤ E₀ r := integral_nonneg fun _ => sq_nonneg _
  have hE₁p (r : ℝ) : 0 ≤ E₁ r := integral_nonneg fun _ => sq_nonneg _
  apply heat_value_gradient_bound (F₀ := F₀) (F₁ := F₁) hL hE₀.continuousOn hE₁.continuousOn
  · intro r hr
    have h := round_normSq_derivative (G := fun t x => -P t x) hU hP.neg hr.1 hDu
    convert h using 1
    simp only [F₀,inner_neg_right,integral_neg]
    ring
  · intro r hr
    have h := round_normSq_derivative (G := fun t x => -Q t x) hV hQ.neg hr.1 hDv
    convert h using 1
    simp only [F₁,inner_neg_right,integral_neg]
    ring
  · intro r hr
    have hC₁ := round_weight_cross_bound (F := U r) (G := V₁ r) (hU.comp (continuous_const.prodMk continuous_id))
      (hV.comp (continuous_const.prodMk continuous_id)) (hB₀ r) hΛ (hBnd₀ r)
    have h := heat_value_gradient_F0_bound (hE₀p r) (hE₁p r) hC₁
    unfold F₀
    rw [hGreen₀ r hr.1]
    linarith only [h]
  · intro r hr
    have hC₁ := round_weight_cross_bound (F := P r) (G := V₁ r) (hP.comp (continuous_const.prodMk continuous_id))
      (hV.comp (continuous_const.prodMk continuous_id)) (hB₁ r) hΛ (hBnd₁ r)
    have hC₂ : |-(∫ x,⟪V₁ r x,B₁ r x⟫_ℝ ∂round n)| ≤
        Λ*Real.sqrt (E₁ r)*Real.sqrt (∫ x,‖P r x‖^2 ∂round n) := by
      rw [abs_neg]
      exact hC₁.trans_eq (by unfold E₁; ring)
    have h := heat_value_gradient_F1_bound (hE₁p r) (integral_nonneg fun _ => sq_nonneg _) hC₂
    unfold F₁
    rw [hGreen₁ r hr.1]
    linarith only [h]

end YauGap.Selection
