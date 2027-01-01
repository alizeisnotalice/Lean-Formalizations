module

public import Gap.Moving.PositiveStressPrimitive
public import Gap.Moving.ActualPrimitiveHighBounds
public import Gap.Moving.CutoffTransitionBound

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

/-- The actual truncated first-order pairing in (W:17), with the original
quartic, the cutoff at (t^{-18}) and (2t^{-18}), and the positive moving
scalar heat primitive. -/
def cutoffPrimitiveEnergy {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} (p : RoundDensityBounds ρ)
    (u : RoundDomain n) (b s t : ℝ) (v : Amb n → ℝ) (f : Amb n → ℝ) : ℝ :=
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value p u)
  let χ := sharpHighMovingCutoff s t v
  let D := obstacleWeightedGrad b p u
  let dJ := stressHeatPrimitiveGradient τ f t (cutoffTime t)
  ∫ y, ⟪(1-χ y) • D y+W y • (-gradS χ y),A y (dJ y)⟫_ℝ ∂τ

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1700000 in
/-- Single-time form of (W:17). The first term is precisely the positive
scalar primitive budget, and every cutoff derivative contributes an
integrable power (t^3). -/
theorem actual_cutoff_energy_bound {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y - obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ t : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (ht : 0 < t) (ht₁ : t ≤ 1)
    (htU : 2*t ≤ ε^2/32) (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*t^48 ≤ 1)
    (hCut : 2*cutoffTime t ≤ ε^2/32)
    (hN : (10^9 : ℝ)*9 ≤ -Real.log t) (hLog : Real.log C₀ ≤ 3*(-Real.log t))
    {D : ℝ≥0} (hD : LipschitzWith D Real.smoothTransition)
    {f : Lp ℝ 2 (weighted ρ)} (hf₀ : 0 ≤ᵐ[weighted ρ] (f : Amb n → ℝ))
    (hf₁ : ∀ᵐ y ∂weighted ρ, f y ≤ M^4) :
    let τ := weighted ρ
    let V := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s V t)
    let ν := τ.withDensity fun y => ENNReal.ofReal |obstacleStressExpression b p pair u y|
    let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
    let B := 2*(24*C₀*Real.exp 1935000)*C
    let D₀ := (68*(D:ℝ)/Real.log 2)*((145/2:ℝ)*(96/95:ℝ)*C+(384/191:ℝ)*Real.sqrt B)
    (τ.withDensity fun y => ENNReal.ofReal (f y)) ≤ σ →
      ENNReal.ofReal |cutoffPrimitiveEnergy (A := A) p u b s t (V t) f| ≤
        (∫⁻ y, positiveStressPrimitive σ t y ∂ν)+ENNReal.ofReal (D₀*s*M^2*K*t^3) := by
  let τ := weighted ρ
  let V := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p pair hε b u q)
  let v := V t
  let σ₀ := obstacleMeasure τ b (weightedH2Value p u)
  let σ := σ₀.restrict (centralBand c₀ C₀ s V t)
  let A₀ := obstacleStressExpression b p pair u
  let ν := τ.withDensity fun y => ENNReal.ofReal |A₀ y|
  let μ := τ.withDensity fun y => ENNReal.ofReal (f y)
  let C := 192*C₀*Real.exp 1935000+bandHeatConstant C₀
  let B := 2*(24*C₀*Real.exp 1935000)*C
  let P := 68*(D:ℝ)/Real.log 2
  let C₀' := (96/95:ℝ)*C
  let B₀ := (384/191:ℝ)*Real.sqrt B
  let D₀ := P*((145/2:ℝ)*(96/95:ℝ)*C+B₀)
  let L := cutoffTime t
  let χ := sharpHighMovingCutoff s t v
  let ζ := fun y => 1-χ y
  let dζ := fun y => -gradS χ y
  let W := obstacleWeight b (weightedH2Value p u)
  let D₁ := obstacleWeightedGrad b p u
  let J := stressHeatPrimitive τ (f : Amb n → ℝ) t L
  let dJ := stressHeatPrimitiveGradient τ (f : Amb n → ℝ) t L
  let I := ∫ y, ⟪ζ y • D₁ y+W y • dζ y,A y (dJ y)⟫_ℝ ∂τ
  let Q₁ := ∫ y, A₀ y*(ζ y*J y) ∂τ
  let Q₂ := ∫ y, J y*⟪D₁ y,A y (dζ y)⟫_ℝ ∂τ
  let Q₃ := ∫ y, W y*⟪dζ y,A y (dJ y)⟫_ℝ ∂τ
  change μ ≤ σ → ENNReal.ofReal |I| ≤
    (∫⁻ y, positiveStressPrimitive σ t y ∂ν)+ENNReal.ofReal (D₀*s*M^2*K*t^3)
  intro hμ
  have hC₀ := hc.trans_le hcc
  have hK := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hC : 0 ≤ C := by unfold C bandHeatConstant; positivity
  have hP : 0 ≤ P := by unfold P; exact div_nonneg (by positivity) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have hC₀' : 0 ≤ C₀' := by unfold C₀'; positivity
  have hB : 0 ≤ B₀ := by unfold B₀; positivity
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hL : 0 < L := Real.rpow_pos_of_pos ht _
  have hdom := obstacleMeasure_bound hn p pair hs.le hε.le hb u q hq hu
  let : IsFiniteMeasure (ENNReal.ofReal (M^4*p.upper) • round n) := ⟨by
    rw [smul_apply,MeasureTheory.measure_univ,smul_eq_mul,mul_one]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le _ hdom
  have hσ : ∀ᵐ y ∂σ, ‖y‖ = Real.sqrt n := ae_restrict_of_ae (obstacleMeasure_support p pair u b)
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p pair hs.le hε.le hu,hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hA₀ := obstacleStressExpression_integrable p pair u b M huM
  have hζ : ∀ᵐ y ∂τ, |ζ y| ≤ 1 := ae_of_all _ fun y => by
    have h := sharpHighScalarCutoff_mem_Icc (s/t^18) (v y)
    change χ y ∈ Icc (0:ℝ) 1 at h
    change |1-χ y| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith only [h.1]
  have hMain : ENNReal.ofReal |Q₁| ≤ ∫⁻ y, positiveStressPrimitive σ t y ∂ν :=
    stressHeatPrimitive_test_dominated hn pair hf₀ hσ hμ t L hζ hA₀.aestronglyMeasurable
  have hhF : 0 ≤ C₀'*s*t^8 := by positivity
  have hhG : 0 ≤ B₀*s*t^4/Real.sqrt t := by positivity
  have hHigh (y : Amb n) (hy : ‖y‖ = Real.sqrt n) (hLevel : (t^18)⁻¹ ≤ v y/s) :
      |J y| ≤ C₀'*s*t^8 ∧ ‖dJ y‖ ≤ B₀*s*t^4/Real.sqrt t := by
    have h := actual_primitive_high_bounds hn p pair hs hε hb hM u q hq hq₀ hu hc hcc ht htU hsmall
      hCut 8 (by norm_num at hN ⊢; exact hN) hLog hy hf₀ hμ hLevel
    refine ⟨h.1,?_⟩
    apply (le_div_iff₀ (Real.sqrt_pos.2 ht)).mpr
    rw [mul_comm]
    have hS : Real.sqrt (t^8) = t^4 := by
      rw [show t^8=(t^4)^2 by ring,Real.sqrt_sq (pow_nonneg ht.le _)]
    have hH := h.2
    change Real.sqrt t*‖dJ y‖ ≤ B₀*s*Real.sqrt (t^8) at hH
    rwa [hS] at hH
  have hTrans := actual_cutoff_transition_bound hn p pair hs hε hb hM u q hq hqK hq₀ hu hE ht htU hD
    hhF hhG hHigh
  have hApproxχ (e : ℝ) (he : 0 < e) :
      ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ y, ‖y‖ = Real.sqrt n →
        |ζ y-g y| ≤ e ∧ ‖dζ y-gradS g y‖ ≤ e := by
    obtain ⟨g,hg,hgA⟩ := actual_sharpHighMovingCutoff_approx hn p pair hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [htU,ht]) he
    refine ⟨fun y => 1-g y,contDiff_const.sub hg,fun y hy => ⟨?_,?_⟩⟩
    · change |(1-χ y)-(1-g y)| ≤ e
      rw [show 1-χ y-(1-g y) = g y-χ y by ring,abs_sub_comm]
      exact (hgA y hy).1
    · have hEq : gradS (fun y => 1-g y) y = -gradS g y := by
        unfold gradS gradient
        rw [fderiv_const_sub (1:ℝ),map_neg,map_neg]
      change ‖-gradS χ y-gradS (fun y => 1-g y) y‖ ≤ e
      rw [hEq,neg_sub_neg]
      simpa only [norm_sub_rev] using (hgA y hy).2
  have hApproxJ := fun e he => stressHeatPrimitive_uniform_jet hn p pair (pow_nonneg hM _) hf₀ hf₁ ht hL (δ := e) he
  have hId : I = Q₁-Q₂+Q₃ :=
    weak_obstacle_cutoff_energy_identity hn p pair u b M huM hApproxχ hApproxJ
  have hTr₁ : |Q₂| ≤ (145/2:ℝ)*C₀'*P*s*M^2*K*t^3 := by
    have hS : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hS₁ : Real.sqrt t ≤ 1 := (Real.sqrt_le_one).mpr ht₁
    have hSt : t ≤ Real.sqrt t := by nlinarith only [Real.sq_sqrt ht.le,mul_le_of_le_one_right hS.le hS₁]
    have hRat : t^8/Real.sqrt t ≤ t^3 := by
      have h₇ : t^8/t = t^7 := by field_simp
      calc
        t^8/Real.sqrt t ≤ t^8/t := div_le_div_of_nonneg_left (pow_nonneg ht.le _) ht hSt
        _ = t^7 := h₇
        _ ≤ t^3 := ?_
      rw [show t^7=t^3*t^4 by ring]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht₁)
    have h := hTrans.1
    change |Q₂| ≤ (145/2:ℝ)*(C₀'*s*t^8)*(P/Real.sqrt t)*M^2*K at h
    exact h.trans ((show (145/2:ℝ)*(C₀'*s*t^8)*(P/Real.sqrt t)*M^2*K =
      ((145/2:ℝ)*C₀'*P*s*M^2*K)*(t^8/Real.sqrt t) by ring).trans_le
      (mul_le_mul_of_nonneg_left hRat (by positivity)))
  have hTr₂ : |Q₃| ≤ B₀*P*s*M^2*K*t^3 := by
    have h := hTrans.2
    change |Q₃| ≤ (B₀*s*t^4/Real.sqrt t)*(P/Real.sqrt t)*M^2*K at h
    refine h.trans_eq ?_
    rw [div_mul_div_comm,← pow_two,Real.sq_sqrt ht.le]
    field_simp
  rw [hId]
  have hAbs : |Q₁-Q₂+Q₃| ≤ |Q₁|+((145/2:ℝ)*C₀'*P*s*M^2*K*t^3+B₀*P*s*M^2*K*t^3) := by
    have h := (abs_add_le (Q₁-Q₂) Q₃).trans (add_le_add (abs_sub Q₁ Q₂) hTr₂)
    exact h.trans ((add_le_add_left (add_le_add_right hTr₁ _) _).trans_eq (by ring))
  refine (ENNReal.ofReal_le_ofReal hAbs).trans ?_
  have hOf : ENNReal.ofReal (|Q₁|+((145/2:ℝ)*C₀'*P*s*M^2*K*t^3+B₀*P*s*M^2*K*t^3)) ≤
      ENNReal.ofReal |Q₁|+ENNReal.ofReal (D₀*s*M^2*K*t^3) := by
    rw [show (145/2:ℝ)*C₀'*P*s*M^2*K*t^3+B₀*P*s*M^2*K*t^3 = D₀*s*M^2*K*t^3 by unfold D₀ C₀'; ring]
    exact ENNReal.ofReal_add_le
  exact hOf.trans (add_le_add_left hMain _)

end YauGap.Moving
