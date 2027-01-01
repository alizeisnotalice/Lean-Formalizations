module

public import Gap.Angular.ActualSingleCentralMultiplier
public import Gap.Angular.ActualPrimitiveHOne
public import Gap.Angular.RankThreeMultiplierLength

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The weak derivative of any fixed smooth function of the actual single
central primitive satisfies the corresponding local volume multiplier. -/
theorem actual_single_central_cutoff_multiplier
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {c C t : ℝ} (hc : 0 < c) (hcC : c ≤ C) (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hBound : ∀ a, |deriv f a| ≤ B)
    {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η)
        :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let V x := scalePrimitive v t x/s
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    (∀ x ∉ centralBand c C s v t, η x = 0) →
    (∫ x,η x^2*‖dH x‖^2 ∂round n) ≤ B^2*(8*C^2*K+408*C^2)*scalarFirstEnergy t η := by
  dsimp only
  intro hSupp
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let V x := scalePrimitive v t x/s
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let dH x := deriv f (V x) • D x
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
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
  change (∫ x,η x^2*‖dH x‖^2 ∂μ) ≤ B^2*(8*C^2*K+408*C^2)*_
  refine hEval.trans ((mul_le_mul_of_nonneg_left
    (actual_single_primitive_central_multiplier hn p h hs hε hb hM u q hq hq₀ hu ht ht₁ htU hc hcC hsmall hη hSupp)
    (sq_nonneg B)).trans_eq ?_)
  change _ = B^2*(8*C^2*K+408*C^2)*_
  dsimp only [K]
  ring

/-- The same multiplier holds for the length of each genuine smooth
tangential three-tensor, with its physical Levi-Civita gradient energy. -/
theorem actual_single_central_rankThree_cutoff_multiplier
    (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ z ∂weighted ρ, |weightedH2Value p q z| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ z ∂weighted ρ, max
      (obstacleY p h ε u z - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) z)
      (obstacleZ p h s ε u z - obstacleZ p h s ε q z) = 0)
    {c C t : ℝ} (hc : 0 < c) (hcC : c ≤ C) (ht : 0 < t) (ht₁ : t ≤ 1) (htU : 2*t ≤ ε^2/32)
    (hsmall : C*Real.exp 1920000*(2^52:ℝ)*t^48 ≤ 1)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {B : ℝ} (hBound : ∀ a, |deriv f a| ≤ B)
    {χ : Amb n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    
    {F : Amb n → RankThree n} (hF : ContDiff ℝ ∞ F) (hFT : TangentRankThree F) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let V x := scalePrimitive v t x/s
    let dH x := deriv f (V x) • (s⁻¹ • scalePrimitiveGradient v t x)
    let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
    (∀ x ∉ centralBand c C s v t, χ x = 0) →
    (∫ x,χ x^2*‖F x‖^2*‖dH x‖^2 ∂round n) ≤
      B^2*(8*C^2*K+408*C^2)*
        (∫ x,(t⁻¹*χ x^2+2*‖gradS χ x‖^2)*‖F x‖^2+2*χ x^2*rankThreeGradientSq F x ∂round n) := by
  dsimp only
  intro hSupp
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let V x := scalePrimitive v t x/s
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let dH x := deriv f (V x) • D x
  let K := (2+4/(1-(2 : ℝ)^(-1/8 : ℝ))^2)*(24*Real.exp 1935000)
  let C' := B^2*(8*C^2*K+408*C^2)
  have hC : 0 ≤ C := hc.le.trans hcC
  have hC' : 0 ≤ C' := by unfold C' K; positivity
  have hV : VolumeHOne V D := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hDf : Continuous (deriv f) := ((show ContDiff ℝ ((∞ : ℕ∞ω)+1) f by simpa using hf).deriv').continuous
  have hdH : MemLp dH 2 (round n) :=
    memLp_round_bdd_smul (hDf.comp_aestronglyMeasurable hV.1.aestronglyMeasurable)
      hV.2.1 (ae_of_all _ fun _ ↦ hBound _)
  exact rankThree_local_multiplier_length hn ht hC' (centralBand c C s v t) hdH
    (fun hη hηS ↦ actual_single_central_cutoff_multiplier hn p h hs hε hb hM u q hq hq₀ hu hc hcC ht ht₁ htU hsmall hf hBound hη hηS)
    hχ hSupp hF hFT

end YauGap.Geometry
