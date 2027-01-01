module

public import Gap.Angular.WeakSmoothComposition
public import Gap.Angular.ActualCentralMultiplier

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual central weight (W h(V_t/s)) and its original cutoff factor
belong to the true volume graph, with the stated weak product rule. -/
theorem actual_central_weight_HOne (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let V x := scalePrimitive v t x/s
    let H x := f (V x)
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
    let W := obstacleWeight b (weightedH2Value p u)
    let dW := obstacleWeightedGrad b p u
    VolumeHOne H dH ∧ VolumeHOne (W*H) (fun x ↦ H x • dW x+W x • dH x) := by
  let μ := round n
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  have hV := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hH := volumeHOne_comp_smooth_compact hV hf hfC
  have huM : ∀ᵐ x ∂τ, weightedH2Value p u x ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hy
    exact hx.trans ((le_abs_self _).trans hy)
  have hW := obstacle_volumeHOne_actual p u b M huM
  have hAB : μ ≪ τ := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have huM' : ∀ᵐ x ∂μ, weightedH2Value p u x ≤ M := hAB huM
  have hBound : ∀ᵐ x ∂μ, |W x| ≤ M^4 := huM'.mono fun x hx ↦ by
    rw [abs_of_nonneg (obstacleWeight_nonneg _ _ _)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith only [hx,hb]) hM) _
  obtain ⟨D,hD,hDB⟩ := exists_abs_bound_of_compact_support hf.continuous hfC
  exact ⟨hH,volumeHOne_mul_bounded hW hH (pow_nonneg hM _) hD hBound (ae_of_all μ fun _ ↦ hDB _)⟩

/-- The central multiplier applies to the derivative of the actual factor
(h(V_t/s)), with explicit dependence on the cutoff derivative bound. -/
theorem actual_central_cutoff_gradient_multiplier (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32)
    (htSmall : (2^53 : ℝ)*Real.exp 1920000*t^24 ≤ 1)
    (hCen : C*s ≤ scaleCeiling s t/(2^52 : ℝ))
    {j : ℤ} (hj : (2 : ℝ)^j ≤ (t^24)⁻¹) (hjC : (2 : ℝ)^(j+1) ≤ C)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {B : ℝ} (hBound : ∀ a, |deriv f a| ≤ B) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let V x := scalePrimitive v t x/s
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
    (∀ x, x ∉ dyadicBand s v j t → η x = 0) →
      (∫ x,η x^2*‖dH x‖^2 ∂round n) ≤
        B^2*(8*C*K*(2:ℝ)^j+408*C^2)*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let V x := scalePrimitive v t x/s
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let dH x := deriv f (V x) • D x
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(48*Real.exp 1935000)
  change (∀ x, x ∉ dyadicBand s v j t → η x = 0) → _
  intro hSupp
  have hV : VolumeHOne V D := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hDf : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hdH : MemLp dH 2 μ := memLp_round_bdd_smul (hDf.comp_aestronglyMeasurable hV.1.aestronglyMeasurable)
    hV.2.1 (ae_of_all μ fun _ ↦ hBound _)
  obtain ⟨L,hL⟩ := norm_ae_bounded_round (round_support n) (hη.continuous.pow 2).continuousOn
  have hηm : AEStronglyMeasurable (fun x ↦ η x^2) μ := (hη.continuous.pow 2).aestronglyMeasurable
  have hHD : Integrable (fun x ↦ η x^2*‖dH x‖^2) μ := (hdH.integrable_norm_pow (by norm_num)).bdd_mul hηm hL
  have hD : Integrable (fun x ↦ η x^2*‖D x‖^2) μ := (hV.2.1.integrable_norm_pow (by norm_num)).bdd_mul hηm hL
  have hEval : (∫ x,η x^2*‖dH x‖^2 ∂μ) ≤ B^2*(∫ x,η x^2*‖D x‖^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono hHD (hD.const_mul _)
    intro x
    change η x^2*‖deriv f (V x) • D x‖^2 ≤ _
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    have hUp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hBound (V x)) 2)
      (mul_nonneg (sq_nonneg (η x)) (sq_nonneg ‖D x‖))
    convert hUp using 1 <;> ring
  change (∫ x,η x^2*‖dH x‖^2 ∂μ) ≤ B^2*(8*C*K*(2:ℝ)^j+408*C^2)*_
  refine hEval.trans ((mul_le_mul_of_nonneg_left
    (actual_primitive_dyadic_multiplier hn p h hs hε hb hM u q hq hq₀ hu ht htU htSmall hCen hj hjC hη hSupp)
    (sq_nonneg B)).trans_eq ?_)
  change _ = B^2*(8*C*K*(2:ℝ)^j+408*C^2)*_
  ring

end YauGap.Geometry
