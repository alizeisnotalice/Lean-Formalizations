module

public import Gap.Geometry.HeatTraceLp

/-! # Three trace estimates with explicit analytic heat inputs -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Geometry

open YauGap.Selection YauGap.Moving YauGap.Recovery

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {K : RoundKernel n}
  {f : Amb n → ℝ}

private theorem heatTraceFactor_pos :
    0 < 1 - (2 : ℝ) ^ (-1 / 4 : ℝ) :=
  sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- The three conclusions of the trace inequality on the literal heat
kernel. The hypotheses record the exact remaining heat evolution inputs:
composition, the round Dirichlet step, and the integrated heat variance. -/
theorem scalar_heat_trace_bounds (hn : 0 < n) (hA : IsStress τ A)
    (hK : IsRoundHeatKernel K) (hf : ContDiff ℝ ∞ f) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hDensity : ∀ t > 0, t ≤ 1 → ∀ y, ‖y‖ = Real.sqrt (n : ℝ) →
      (∫ x, K t x y ∂τ) ≤ D / Real.sqrt t)
    (hCompose : ∀ t > 0, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
      heatApply K t (fun y => f y - heatApply K t f y) x =
        heatApply K t f x - heatApply K (2 * t) f x)
    (hRoundStep : ∀ t > 0, t ≤ 1 → (∫ x, (f x - heatApply K t f x) ^ 2 ∂round n) ≤
      2 * t * ∫ x, ‖gradS f x‖ ^ 2 ∂round n)
    (hHeatVariance : ∀ t > 0, t ≤ 1 →
      (∫ x, heatApply K t (fun y => f y ^ 2) x ∂τ) - (∫ x, heatApply K t f x ^ 2 ∂τ) ≤
        F * Real.sqrt t * ∫ x, ‖gradS f x‖ ^ 2 ∂round n)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    let G := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
    let L := ∫ x, f x ^ 2 ∂round n
    let B := Real.sqrt (2 * D) / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))
    let C := Real.sqrt D + B
    ‖stressHeatLp hA hK hf 0 - stressHeatLp hA hK hf t‖ ≤ B * t ^ (1 / 4 : ℝ) * Real.sqrt G ∧
    ‖stressHeatLp hA hK hf 0‖ ≤ C * Real.sqrt (L + G) ∧
    |(∫ x, heatApply K t (fun y => f y ^ 2) x ∂τ) - (∫ x, f x ^ 2 ∂τ)| ≤
      (F + (2 * C + B) * B) * t ^ (1 / 4 : ℝ) * (L + G) := by
  let G := ∫ x, ‖gradS f x‖ ^ 2 ∂round n
  let L := ∫ x, f x ^ 2 ∂round n
  let B := Real.sqrt (2 * D) / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))
  let C := Real.sqrt D + B
  let U := stressHeatLp hA hK hf
  have hG : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) heatTraceFactor_pos.le
  have hC : 0 ≤ C := add_nonneg (Real.sqrt_nonneg _) hB
  have hStep (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
      ‖U 0 - U r‖ ≤ B * r ^ (1 / 4 : ℝ) * Real.sqrt G := by
    have he := scalar_heat_trace_difference hn hA hK hf hD hDensity hCompose hRoundStep hr hr1
    change _ ≤ Real.sqrt (2 * D * G) * r ^ (1 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) at he
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * D)] at he
    convert he using 1
    unfold B
    ring
  have hBase : ‖U 1‖ ≤ Real.sqrt D * Real.sqrt L := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt hL, real_Lp_normSq]
    have hU : (∫ x, U 1 x ^ 2 ∂τ) = ∫ x, heatApply K 1 f x ^ 2 ∂τ :=
      integral_congr_ae ((stressHeatLp_ae hA hK hf (t := 1) zero_le_one).mono
        fun x hx => congrArg (fun a : ℝ => a ^ 2) hx)
    rw [hU]
    exact scalar_heat_trace_smoothing hn hA hK zero_lt_one (by
      simpa only [Real.sqrt_one, div_one] using hDensity 1 zero_lt_one le_rfl) hf
  have hV : ‖U 0‖ ≤ C * Real.sqrt (L + G) := by
    have hVG := Real.sqrt_le_sqrt (le_add_of_nonneg_left hL : G ≤ L + G)
    have hVL := Real.sqrt_le_sqrt (le_add_of_nonneg_right hG : L ≤ L + G)
    have he := norm_sub_le_norm_sub_add_norm_sub (U 0) (U 1) 0
    rw [sub_zero, sub_zero] at he
    have hd := hStep 1 zero_lt_one le_rfl
    rw [Real.one_rpow, mul_one] at hd
    apply he.trans ((add_le_add hd hBase).trans ?_)
    dsimp only [C]
    rw [add_mul]
    linarith only [mul_le_mul_of_nonneg_left hVG hB,
      mul_le_mul_of_nonneg_left hVL (Real.sqrt_nonneg D)]
  have hrate : t ^ (1 / 4 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow ht.le ht1 (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hT : ‖U t‖ ≤ (C + B) * Real.sqrt (L + G) := by
    have he := norm_sub_le_norm_sub_add_norm_sub (U t) (U 0) 0
    rw [sub_zero, sub_zero, norm_sub_rev] at he
    have hd := hStep t ht ht1
    have hr := mul_le_of_le_one_right hB hrate
    have ha : 0 ≤ B * t ^ (1 / 4 : ℝ) := by positivity
    have hG' := Real.sqrt_le_sqrt (le_add_of_nonneg_left hL : G ≤ L + G)
    apply he.trans ((add_le_add hd hV).trans ?_)
    rw [add_mul]
    linarith only [mul_le_mul_of_nonneg_left hG' ha,
      mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (L + G))]
  refine ⟨hStep t ht ht1, hV, ?_⟩
  let M := ∫ x, heatApply K t (fun y => f y ^ 2) x ∂τ
  have hSq (r : ℝ) (hr : 0 ≤ r) : ‖U r‖ ^ 2 = ∫ x, heatApply K r f x ^ 2 ∂τ := by
    rw [real_Lp_normSq]
    exact integral_congr_ae ((stressHeatLp_ae hA hK hf hr).mono
      fun x hx => congrArg (fun a : ℝ => a ^ 2) hx)
  have hU0 : ‖U 0‖ ^ 2 = ∫ x, f x ^ 2 ∂τ := by
    have hz : heatApply K 0 f = f := by funext x; simp [heatApply]
    rw [hSq 0 le_rfl, hz]
  have hVar : M - ‖U t‖ ^ 2 ≤ F * Real.sqrt t * G := by rw [hSq t ht.le]; exact hHeatVariance t ht ht1
  have hVar₀ : 0 ≤ M - ‖U t‖ ^ 2 := by
    rw [hSq t ht.le]
    apply sub_nonneg.mpr
    have hRound := isotropic_round_stress hn
    have hJ (x : Amb n) (hx : ‖x‖ = Real.sqrt (n : ℝ)) :
        heatApply K t f x ^ 2 ≤ heatApply K t (fun y => f y ^ 2) x := by
      have hk : Continuous (K t x) := (hK.1 t ht).continuous.comp (continuous_const.prodMk continuous_id)
      simp only [heatApply, ite_eq_right ht.ne']
      exact weighted_square_jensen (hRound.integrable hk)
        ((round_support n).mono fun y hy => (hK.2.1 t ht x y hx hy).1.le)
        (hK.2.2.1 t ht x hx) (hRound.integrable (hk.mul hf.continuous))
        (hRound.integrable (hk.mul (hf.continuous.pow 2)))
    apply integral_mono_ae (hA.integrable (((hK.2.2.2 f hf).2.1 t ht).continuous.pow 2))
      (hA.integrable (((hK.2.2.2 _ (hf.pow 2)).2.1 t ht).continuous)) (hA.2.1.mono hJ)
  change |M - (∫ x, f x ^ 2 ∂τ)| ≤ _
  rw [← hU0]
  apply (heat_trace_square_mass (U t) (U 0) hVar₀ hVar).trans
  have hSmall : Real.sqrt t ≤ t ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num)
  have hG' := Real.sqrt_le_sqrt (le_add_of_nonneg_left hL : G ≤ L + G)
  have hQ := mul_le_mul_of_nonneg_left hG' (show 0 ≤ B * t ^ (1 / 4 : ℝ) by positivity)
  have hStep' := (hStep t ht ht1).trans hQ
  rw [norm_sub_rev (U t) (U 0)]
  have hSum : ‖U t‖ + ‖U 0‖ ≤ (2 * C + B) * Real.sqrt (L + G) := by linarith only [hT,hV]
  have hm := mul_le_mul hSum hStep' (norm_nonneg _) (by positivity)
  have hm' : (2 * C + B) * Real.sqrt (L + G) *
      (B * t ^ (1 / 4 : ℝ) * Real.sqrt (L + G)) =
        ((2 * C + B) * B) * t ^ (1 / 4 : ℝ) * (L + G) := by
    conv_rhs => rw [← Real.sq_sqrt (add_nonneg hL hG)]
    ring
  rw [hm'] at hm
  have hn' : F * Real.sqrt t * G ≤ F * t ^ (1 / 4 : ℝ) * (L + G) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hSmall hF) (le_add_of_nonneg_left hL) hG (by positivity)
  change F * Real.sqrt t * G + (‖U t‖ + ‖U 0‖) * ‖U 0 - U t‖ ≤
    (F + (2 * C + B) * B) * t ^ (1 / 4 : ℝ) * (L + G)
  linarith only [hm, hn']

end YauGap.Geometry
