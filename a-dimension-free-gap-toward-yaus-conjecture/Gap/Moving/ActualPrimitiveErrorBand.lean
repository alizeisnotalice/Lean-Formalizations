module

public import Gap.Moving.ActualOmittedPrimitiveBand
public import Gap.Moving.ActualPrimitiveErrorSplit
public import Gap.Moving.ActualBandHeatMoments
public import Gap.Moving.ActualAuxiliaryZeroBandMoment
public import Gap.Moving.ActualAuxiliaryBandMoment
public import Gap.Moving.EarlyAuxiliaryZeroGradient
public import Gap.Moving.TailGradientBudget

@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

private theorem norm_four_sq {V : Type*} [NormedAddCommGroup V] (a b c d : V) :
    ‖a+b+c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h : ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
    (norm_add_le (a+b+c) d).trans
      (add_le_add_left ((norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)) _)
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h₁,sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]

set_option maxHeartbeats 1400000 in
/-- All four genuine terms in the primitive-gradient part of (W:18a),
integrated on the original actual central obstacle band. -/
theorem actual_primitive_error_band {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K)
    (hE : (∫ y, ⟪A y (Selection.roundH2Gradient u y),Selection.roundH2Gradient u y⟫_ℝ
      ∂weighted ρ) ≤ 9*K)
    {t c₀ C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (htU : 2*t ≤ ε^2/32)
    (hCut : 4*cutoffTime t ≤ ε^2/32)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hN : (4*10^9 : ℝ) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let U := ε^2/32
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let W := obstacleWeight b (weightedH2Value p u)
    let F := sharpHighObstacleWeight s t b p u (v t)
    let C := auxiliaryCorrectionCoeff ε
    let P := 68*(D:ℝ)/Real.log 2
    let Q := 24*C₀*Real.exp 1935000
    let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B₂ := 64*C₀*J*(289+2*P^2)*M^2
    let B₃ := 4*C₀*Q*C*(6/(13/4)+10/92)*M^2
    let B₇ := 4*C₀*Q*(1+C*U^4)*(48/96)*M^2
    (∫⁻ x, ENNReal.ofReal
      (‖scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t (cutoffTime t) x‖^2) ∂σ) ≤
      ENNReal.ofReal (B₂*s^2*K*t^2)+ENNReal.ofReal (B₃*s^2*K*t^3)+ENNReal.ofReal (B₇*s^2*K*t^7) := by
  let τ := weighted ρ
  let U := ε^2/32
  let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
  let L := cutoffTime t
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let W := obstacleWeight b (weightedH2Value p u)
  let F := sharpHighObstacleWeight s t b p u (v t)
  let C := auxiliaryCorrectionCoeff ε
  let P := 68*(D:ℝ)/Real.log 2
  let Q := 24*C₀*Real.exp 1935000
  let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B₂ := 64*C₀*J*(289+2*P^2)*M^2
  let B₃ := 4*C₀*Q*C*(6/(13/4)+10/92)*M^2
  let B₇ := 4*C₀*Q*(1+C*U^4)*(48/96)*M^2
  let H := actualMovingDensity hn p pair hε b u q
  let G := intrinsicAuxiliaryGraph hn p pair (pow_pos hε 2) |weightedH2Value p q|
  let R := fun l => stressHeatApply τ (auxiliaryQuartic C l p (G l)) l
  let f₁ := fun x => ENNReal.ofReal (∫ l in Ioo 0 t, R l x/l)
  let f₂ := fun x => ENNReal.ofReal (∫ l in Ioc t L, (t/l)^96*R l x/l)
  let f₃ := fun x => ENNReal.ofReal (∫ l in Ioc L U, (timeKernel t l/l)*H l x)
  let f₄ := fun x => ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t L x‖^2)
  let k₁ := ENNReal.ofReal (6*C₀*s)
  let k₂ := ENNReal.ofReal (10*C₀*s)
  let k₃ := ENNReal.ofReal (48*C₀*s)
  let A₃ := Q*C*(M^2*K)*s
  let A₇ := Q*(1+C*U^4)*(M^2*K)*s
  have hC₀ := hc.trans_le hcc
  have hK := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hJ : 0 ≤ J := by unfold J bandHeatConstant; positivity
  have hLt : t ≤ L := (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
    (Real.rpow_one _)
  have hLp := ht.trans_le hLt
  have hL₂ : L ≤ 2*cutoffTime t := by dsimp only [L]; linarith only [hLp]
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hCut,hLp]
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have hV : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht (hLt.trans hLU)
      (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hBand : MeasurableSet (centralBand c₀ C₀ s v t) :=
    (measurableSet_le measurable_const hV.measurable).inter (measurableSet_le hV.measurable measurable_const)
  have hPt : ∀ᵐ x ∂σ, ENNReal.ofReal
      (‖scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x‖^2) ≤
      4*(k₁*f₁ x+k₂*f₂ x+k₃*f₃ x+f₄ x) := by
    filter_upwards [hσ,ae_restrict_mem hBand] with x hx hB
    let a := ∫ l in Ioo 0 t, gradS (R l) x
    let b := ∫ l in Ioc t L, ((t/l)^96) • gradS (R l) x
    let c := ∫ l in Ioc L U, (timeKernel t l/l) • gradS (activeSaturation s H l) x
    let d := stressHeatPrimitiveGradient τ F t L x
    have hEq : scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x = a+b+c+d :=
      actual_primitive_gradient_error_split hn p pair hs hε hb hM u q hq hq₀ hu hqK hE
        ht ht₁ hC₀ htU hCut htSmall hSmall hD hx hB.2
    have ha : ‖a‖^2 ≤ 6*v t x*(∫ l in Ioo 0 t, R l x/l) :=
      actual_short_auxiliary_gradient_budget hn p pair hs hε hb hM u q hq hq₀ hu
        ht hC₀ (hLt.trans hL₂) htU hCut htSmall hSmall hx hB.2
    have hb' : ‖b‖^2 ≤ 10*v t x*(∫ l in Ioc t L, (t/l)^96*R l x/l) :=
      actual_early_auxiliary_gradient_budget hn p pair hs hε hb hM u q hq hq₀ hu
        ht hC₀ hLt hL₂ htU hCut htSmall hSmall hx hB.2
    have hc' : ‖c‖^2 ≤ 48*v t x*(∫ l in Ioc L U, timeKernel t l/l*H l x) :=
      actual_tail_gradient_budget hn p pair hs hε hb hM u q hq hq₀ hu ht hLt hLU hx
    have hpos : 0 ≤ v t x := (actual_temporal_moving_scale hn p pair hs hε hb hM u q hq hq₀ hu ht htU hx).1.le
    have hLift {z y : ℝ} {j : ℝ} (hy : 0 ≤ y) (hj : 0 ≤ j) (h : y ≤ j*v t x*z) :
        ENNReal.ofReal y ≤ ENNReal.ofReal (j*C₀*s)*ENNReal.ofReal z := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      by_cases hz : 0 ≤ z
      · exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB.2 hj) hz).trans_eq (by ring))
      · have hp : j*v t x*z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj hpos) (le_of_not_ge hz)
        have hy₀ : y = 0 := le_antisymm (h.trans hp) hy
        have hJ := (mul_le_mul_of_nonneg_left hB.1 (show 0 ≤ j from hj))
        have hx₀ : 0 < v t x := mul_pos hc hs |>.trans_le hB.1
        have hj₀ : j = 0 := by
          by_contra hh
          have hh' := lt_of_le_of_ne hj (Ne.symm hh)
          exact (not_lt_of_ge (hy.trans h)) (mul_neg_of_pos_of_neg (mul_pos hh' hx₀) (lt_of_not_ge hz))
        rw [hy₀,hj₀]
        simp
    rw [hEq]
    refine (ENNReal.ofReal_le_ofReal (norm_four_sq a b c d)).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
    refine mul_le_mul_right ?_ _
    have h₁ : ENNReal.ofReal (‖a‖^2) ≤ k₁*f₁ x := hLift (sq_nonneg _) (by norm_num) ha
    have h₂ : ENNReal.ofReal (‖b‖^2) ≤ k₂*f₂ x := hLift (sq_nonneg _) (by norm_num) hb'
    have h₃ : ENNReal.ofReal (‖c‖^2) ≤ k₃*f₃ x := hLift (sq_nonneg _) (by norm_num) hc'
    have hAB : ENNReal.ofReal (‖a‖^2+‖b‖^2) ≤ k₁*f₁ x+k₂*f₂ x :=
      ENNReal.ofReal_add_le.trans (add_le_add h₁ h₂)
    have hABC : ENNReal.ofReal (‖a‖^2+‖b‖^2+‖c‖^2) ≤ k₁*f₁ x+k₂*f₂ x+k₃*f₃ x :=
      ENNReal.ofReal_add_le.trans (add_le_add hAB h₃)
    exact ENNReal.ofReal_add_le.trans (add_le_add hABC (le_refl (f₄ x)))
  change (∫⁻ x, ENNReal.ofReal
      (‖scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t L x‖^2) ∂σ) ≤
      ENNReal.ofReal (B₂*s^2*K*t^2)+ENNReal.ofReal (B₃*s^2*K*t^3)+ENNReal.ofReal (B₇*s^2*K*t^7)
  refine (lintegral_mono_ae hPt).trans ?_
  have h₁ := actual_auxiliary_zero_band_moment hn p pair hs hε hb hM u q hq hqK hq₀ hu
    hc hcc ht htU hsmall
  have h₂ := actual_auxiliary_band_moment hn p pair hs hε hb hM u q hq hqK hq₀ hu
    hc hcc ht htU hLU hsmall
  have h₃ := actual_tail_band_moment hn p pair hs hε hb hM u q hq hqK hq₀ hu hE
    hc hcc ht ht₁ htU hLU hsmall
  have h₄ := actual_omitted_primitive_band_bound hn p pair hs hε hb hM u q hq hq₀ hu hqK hE
    ht ht₁ hc hcc htU hCut htSmall hSmall hsmall hN hLog hD
  have hA₁ : AEMeasurable f₁ σ := h₁.1
  have hA₂ : AEMeasurable f₂ σ := h₂.1
  have hA₃ : AEMeasurable f₃ σ := h₃.1
  have hM₁ : AEMeasurable (fun x => k₁*f₁ x) σ := aemeasurable_const.mul hA₁
  have hM₂ : AEMeasurable (fun x => k₂*f₂ x) σ := aemeasurable_const.mul hA₂
  have hM₃ : AEMeasurable (fun x => k₃*f₃ x) σ := aemeasurable_const.mul hA₃
  have hM₁₂ : AEMeasurable (fun x => k₁*f₁ x+k₂*f₂ x) σ := hM₁.add hM₂
  have hM₁₂₃ : AEMeasurable (fun x => k₁*f₁ x+k₂*f₂ x+k₃*f₃ x) σ := hM₁₂.add hM₃
  rw [lintegral_const_mul' (4:ℝ≥0∞) _ (by norm_num),lintegral_add_left' hM₁₂₃,
    lintegral_add_left' hM₁₂,lintegral_add_left' hM₁,
    lintegral_const_mul' k₁ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' k₂ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' k₃ _ ENNReal.ofReal_ne_top]
  have i₁ : (∫⁻ x, f₁ x ∂σ) ≤ ENNReal.ofReal ((A₃/(13/4))*t^3) := h₁.2
  have i₂ : (∫⁻ x, f₂ x ∂σ) ≤ ENNReal.ofReal ((A₃/92)*t^3) := h₂.2
  have i₃ : (∫⁻ x, f₃ x ∂σ) ≤ ENNReal.ofReal ((A₇/96)*t^7) := h₃.2
  have i₄ : (∫⁻ x, f₄ x ∂σ) ≤ ENNReal.ofReal ((16*C₀*J*(289+2*P^2)*M^2)*s^2*K*t^2) := h₄
  refine (mul_le_mul_right (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right i₁ _) (mul_le_mul_right i₂ _)) (mul_le_mul_right i₃ _)) i₄) _).trans_eq ?_
  unfold k₁ k₂ k₃
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 6*C₀*s),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10*C₀*s),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 48*C₀*s),
    ← ENNReal.ofReal_add (by unfold A₃; positivity) (by unfold A₃; positivity),
    ← ENNReal.ofReal_add (by unfold A₃; positivity) (by unfold A₇; positivity),
    ← ENNReal.ofReal_add (by unfold A₃ A₇; positivity) (by positivity),
    show (4:ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ← ENNReal.ofReal_add (by unfold B₂; positivity) (by unfold B₃; positivity),
    ← ENNReal.ofReal_add (by unfold B₂ B₃; positivity) (by unfold B₇; positivity)]
  congr 1
  unfold B₂ B₃ B₇ A₃ A₇
  ring

end YauGap.Moving
