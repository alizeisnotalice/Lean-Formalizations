module

public import Gap.Geometry.CommonPrimitiveErrorSplit
public import Gap.Geometry.CommonAuxiliaryGradientBudget
public import Gap.Geometry.CommonAuxiliaryBandMoments
public import Gap.Geometry.CommonTailGradientBudget
public import Gap.Geometry.CommonTailBandMoment
public import Gap.Geometry.CommonOmittedPrimitiveBand

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ENNReal NNReal ContDiff

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

private theorem norm_four_sq {V : Type*} [NormedAddCommGroup V] (a b c d : V) :
    ‖a+b+c+d‖^2 ≤ 4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2) := by
  have h : ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ :=
    (norm_add_le (a+b+c) d).trans
      (add_le_add_left ((norm_add_le (a+b) c).trans (add_le_add_left (norm_add_le a b) _)) _)
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith only [h₁,sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
    sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)]


set_option maxHeartbeats 2400000 in
/-- The actual common primitive-gradient error on the original common
band has the two, three, and seven powers of outer time. -/
theorem common_primitive_error_band (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t c₀ C₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (hc : 0 < c₀) (hcc : c₀ ≤ C₀)
    (htU : 2*t ≤ Q.U) (hCut : 4*cutoffTime t ≤ Q.U)
    (htSmall : C₀*(2^52 : ℝ)*t^48 ≤ 1) (hSmall : C₀*(2^196 : ℝ)*t^36 ≤ 1)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hN : (4*10^9 : ℝ) ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition) :
    let τ := weighted ρ
    let v := Q.scale
    let σ := Q.law.restrict (centralBand c₀ C₀ s v t)
    let W := Q.weight
    let F := commonOmittedWeight Q t
    let P := 68*(D:ℝ)/Real.log 2
    let B := 24*C₀*Real.exp 1935000
    let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let K₀ := ∫ x,W x ∂τ
    let K₁ := ∫ x,commonFisherBase Q x ∂τ
    let K₂ := commonCorrectionMass Q
    let B₂ := (64*C₀*J)*(2*K₁+(1+2*P^2)*K₀)
    let B₃ := 4*C₀*B*(6/(13/4)+10/92)*K₂
    let B₇ := 4*C₀*B*(K₀+K₂*Q.U^4)*(48/96)
    (∫⁻ x,ENNReal.ofReal
      (‖scalePrimitiveGradient v t x-stressHeatPrimitiveGradient τ (W-F) t (cutoffTime t) x‖^2) ∂σ) ≤
      ENNReal.ofReal (B₂*s^2*t^2)+ENNReal.ofReal (B₃*s^2*t^3)+ENNReal.ofReal (B₇*s^2*t^7) := by
  let τ := weighted ρ
  let U := Q.U
  let v := Q.scale
  let L := cutoffTime t
  let σ₀ := Q.law
  let σ := σ₀.restrict (centralBand c₀ C₀ s v t)
  let W := Q.weight
  let F := commonOmittedWeight Q t
  let P := 68*(D:ℝ)/Real.log 2
  let B := 24*C₀*Real.exp 1935000
  let J := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let K₀ := ∫ x,W x ∂τ
  let K₁ := ∫ x,commonFisherBase Q x ∂τ
  let K₂ := commonCorrectionMass Q
  let B₂ := (64*C₀*J)*(2*K₁+(1+2*P^2)*K₀)
  let B₃ := 4*C₀*B*(6/(13/4)+10/92)*K₂
  let B₇ := 4*C₀*B*(K₀+K₂*U^4)*(48/96)
  let H := Q.raw
  let R := commonHeatedCorrection Q
  let f₁ := fun x => ENNReal.ofReal (∫ l in Ioo 0 t, R l x/l)
  let f₂ := fun x => ENNReal.ofReal (∫ l in Ioc t L, (t/l)^96*R l x/l)
  let f₃ := fun x => ENNReal.ofReal (∫ l in Ioc L U, (timeKernel t l/l)*H l x)
  let f₄ := fun x => ENNReal.ofReal (‖stressHeatPrimitiveGradient τ F t L x‖^2)
  let k₁ := ENNReal.ofReal (6*C₀*s)
  let k₂ := ENNReal.ofReal (10*C₀*s)
  let k₃ := ENNReal.ofReal (48*C₀*s)
  let A₃ := B*K₂*s
  let A₇ := B*(K₀+K₂*U^4)*s
  have hC₀ := hc.trans_le hcc
  have hK₀ : 0 ≤ K₀ := integral_nonneg (Q.weight_bounded hs.le).1
  have hK₁ : 0 ≤ K₁ := by
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    exact add_nonneg ((Q.weight_bounded hs.le).1 x) (div_nonneg (hx.2.2.1 _) ((Q.weight_bounded hs.le).1 x))
  have hK₂ := commonCorrectionMass_nonneg Q
  have hB : 0 ≤ B := by unfold B; positivity
  have hJ : 0 ≤ J := by unfold J bandHeatConstant; positivity
  have hLt : t ≤ L := (Real.rpow_le_rpow_of_exponent_ge ht ht₁ (by norm_num : (11/12:ℝ) ≤ 1)).trans_eq'
    (Real.rpow_one _)
  have hLp := ht.trans_le hLt
  have hL₂ : L ≤ 2*cutoffTime t := by dsimp only [L]; linarith only [hLp]
  have hLU : L ≤ U := by dsimp only [U]; linarith only [hCut,hLp]
  have hσ : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n := ae_restrict_of_ae
    ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hV : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    rw [Metric.mem_sphere,dist_zero_right] at hx
    exact (Q.spatial hs ht (hLt.trans hLU) hx).2.2.1.continuous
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
      common_primitive_gradient_error_split Q hs ht ht₁ hC₀ htU hCut htSmall hSmall hx hB.2
    have ha : ‖a‖^2 ≤ 6*v t x*(∫ l in Ioo 0 t,R l x/l) :=
      common_short_auxiliary_gradient_budget Q hs ht hC₀ (hLt.trans hL₂) htU hCut htSmall hSmall hx hB.2
    have hb' : ‖b‖^2 ≤ 10*v t x*(∫ l in Ioc t L,(t/l)^96*R l x/l) :=
      common_early_auxiliary_gradient_budget Q hs ht hC₀ hLt hL₂ htU hCut htSmall hSmall hx hB.2
    have hc' : ‖c‖^2 ≤ 48*v t x*(∫ l in Ioc L U,timeKernel t l/l*H l x) :=
      common_tail_gradient_budget Q hs ht hLt hLU hx
    have hpos : 0 ≤ v t x := (Q.temporal hs hx ht htU).1.le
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
      ENNReal.ofReal (B₂*s^2*t^2)+ENNReal.ofReal (B₃*s^2*t^3)+ENNReal.ofReal (B₇*s^2*t^7)
  refine (lintegral_mono_ae hPt).trans ?_
  have h₁ := common_auxiliary_zero_band_moment Q hs hc hcc ht htU hsmall
  have h₂ := common_auxiliary_band_moment Q hs hc hcc ht htU hLU hsmall
  have h₃ := common_tail_band_moment Q hs hc hcc ht ht₁ htU hLU hsmall
  have h₄ := common_omitted_primitive_band_bound Q hs ht ht₁ hc hcc htU hCut htSmall hSmall hsmall hN hLog hD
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
  have i₄ : (∫⁻ x, f₄ x ∂σ) ≤ ENNReal.ofReal ((16*C₀*J)*s^2*t^2*(2*K₁+(1+2*P^2)*K₀)) := h₄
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

end YauGap.Geometry
