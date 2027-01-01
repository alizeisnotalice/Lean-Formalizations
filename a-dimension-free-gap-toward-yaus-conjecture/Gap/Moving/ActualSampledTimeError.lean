module

public import Gap.Moving.ActualTimeErrorBudget

@[expose] public noncomputable section

open MeasureTheory Set InnerProductSpace
open scoped ENNReal InnerProductSpace

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection

/-- The time error estimate for the actual complementary-stress normal
sampling, with a dimension-independent constant multiplying (s^2 K). -/
theorem actual_sampled_time_error {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s ε b M K : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hqK : ‖weightedH2Value p q‖^2 ≤ K) (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p pair ε u y-weightedH2Value p (intrinsicHeatAverageGraph hn p pair (ε^2) q) y)
      (obstacleZ p pair s ε u y-obstacleZ p pair s ε q y) = 0)
    (hE : (∫ x, ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ ∂weighted ρ) ≤ 9*K)
    {c₀ C₀ T : ℝ} (hc : 0 < c₀) (hcc : c₀ ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ ε^2/32) (hCut : 4*cutoffTime T ≤ ε^2/32)
    (hsmall : C₀*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (hSmall : C₀*(2^196 : ℝ)*T^36 ≤ 1) :
    let τ := weighted ρ
    let S := {x : Amb n // ‖x‖ = Real.sqrt n}
    let U := ε^2/32
    let W := obstacleWeight b (weightedH2Value p u)
    let v := movingScale s U heatCutoff (actualScaleInput hn p pair hε b u q)
    let σ := fun t => (obstacleMeasure τ b (weightedH2Value p u)).restrict (centralBand c₀ C₀ s v t)
    let C := auxiliaryCorrectionCoeff ε
    let D := (24*C₀*Real.exp 1935000)*M^2
    let C₇ := ENNReal.ofReal (3*C₀*96^2*48*(D*(1+C*U^4)/96)/7)
    let C₃ := ENNReal.ofReal (3*C₀*96^2*10*(D*C/92)/3)
    let Cₑ := ENNReal.ofReal (3*C₀*(96/94 : ℝ)*bandLogTimeConstant c₀ C₀*(144*M^2))
    ∃ r : S → Fin (n+2) → ℝ, ∃ ν : S → Fin (n+2) → Amb n,
      (∀ i, Measurable (r · i) ∧ Measurable (ν · i)) ∧
      (∀ x, (∀ i, 0 ≤ r x i) ∧ (∑ i, r x i) = 1 ∧
        (∀ i, ‖ν x i‖ = 1 ∧ ⟪x.val, ν x i⟫_ℝ = 0) ∧
        (∑ i, r x i • rankOne ℝ (ν x i) (ν x i)) = complement A x.val) ∧
      (∫⁻ w in Iic (Real.log T), (∫⁻ x, averageTimeIdentityError τ A W v r ν (Real.exp w)
        (cutoffTime (Real.exp w)) x ∂σ (Real.exp w))) ≤
        (C₇+C₃+Cₑ)*ENNReal.ofReal (s^2*K) := by
  let U := ε^2/32
  let C := auxiliaryCorrectionCoeff ε
  let D := (24*C₀*Real.exp 1935000)*M^2
  let B₇ := 3*C₀*96^2*48*(D*(1+C*U^4)/96)
  let B₃ := 3*C₀*96^2*10*(D*C/92)
  let Bₑ := 3*C₀*(96/94 : ℝ)*bandLogTimeConstant c₀ C₀*(144*M^2)
  let J := s^2*K
  have hC₀ := hc.trans_le hcc
  have hK := (sq_nonneg ‖weightedH2Value p q‖).trans hqK
  have hJ : 0 ≤ J := by unfold J; positivity
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hB₇ : 0 ≤ B₇ := by unfold B₇; positivity
  have hB₃ : 0 ≤ B₃ := by unfold B₃; positivity
  have hLog : 0 ≤ bandLogTimeConstant c₀ C₀ := by
    have hlog' : 0 ≤ Real.log (C₀/c₀) := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have hlog₂ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hDen : 0 < 1-Real.exp (-bandHeatExponent/2) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by unfold bandHeatExponent; norm_num))
    have hQ : 0 ≤ bandOccupationConstant c₀ C₀ := by
      dsimp only [bandOccupationConstant]
      exact div_nonneg (by unfold bandHeatExponent; positivity) hDen.le
    dsimp only [bandLogTimeConstant,bandHeatConstant]
    positivity
  obtain ⟨r,ν,hM',hnorm⟩ := smoothPair_normal_sampling hn pair
  refine ⟨r,ν,hM',hnorm,?_⟩
  have hr (x : {x : Amb n // ‖x‖ = Real.sqrt n}) : (∀ i, 0 ≤ r x i) ∧ ∑ i, r x i = 1 :=
    ⟨(hnorm x).1,(hnorm x).2.1⟩
  have hν := fun x => (hnorm x).2.2.1
  have h := actual_time_error_budget hn p pair hs hε hb hM u q hq hqK hq₀ hu hE hc hcc hT hT₁ hTU
    hCut hsmall hSmall r ν hr hν
  have hB₇eq : 3*(C₀*s)*96^2*48*
      ((24*C₀*Real.exp 1935000*(M^2*K)*s)*(1+C*U^4)/96) = B₇*J := by
    unfold B₇ D J
    ring
  have hB₃eq : 3*(C₀*s)*96^2*10*((24*C₀*Real.exp 1935000*(M^2*K)*s)*C/92) = B₃*J := by
    unfold B₃ D J
    ring
  have hBₑeq : (3*(C₀*s))*((96/94 : ℝ)*bandLogTimeConstant c₀ C₀*s)*(144*M^2*K) = Bₑ*J := by
    unfold Bₑ J
    ring
  dsimp only at h ⊢
  change _ ≤ ENNReal.ofReal (3*(C₀*s)*96^2*48*
      ((24*C₀*Real.exp 1935000*(M^2*K)*s)*(1+C*U^4)/96))*ENNReal.ofReal (T^7/7)+
    ENNReal.ofReal (3*(C₀*s)*96^2*10*((24*C₀*Real.exp 1935000*(M^2*K)*s)*C/92))*ENNReal.ofReal (T^3/3)+
    ENNReal.ofReal (3*(C₀*s))*ENNReal.ofReal ((96/94:ℝ)*bandLogTimeConstant c₀ C₀*s)*
      ENNReal.ofReal (144*M^2*K) at h
  rw [hB₇eq,hB₃eq,← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(C₀*s)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 3*(C₀*s)*((96/94:ℝ)*bandLogTimeConstant c₀ C₀*s)),hBₑeq] at h
  refine h.trans ?_
  have hT₇ : T^7/7 ≤ 1/7 := div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num)
  have hT₃ : T^3/3 ≤ 1/3 := div_le_div_of_nonneg_right (pow_le_one₀ hT.le hT₁) (by norm_num)
  have h₇ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hT₇) (ENNReal.ofReal (B₇*J))
  have h₃ := mul_le_mul_right (ENNReal.ofReal_le_ofReal hT₃) (ENNReal.ofReal (B₃*J))
  have hBe : 0 ≤ Bₑ := by unfold Bₑ; positivity
  refine (add_le_add_left (add_le_add h₇ h₃) (ENNReal.ofReal (Bₑ*J))).trans_eq ?_
  change _ = (ENNReal.ofReal (B₇/7)+ENNReal.ofReal (B₃/3)+ENNReal.ofReal Bₑ)*ENNReal.ofReal J
  rw [add_mul,add_mul,← ENNReal.ofReal_mul (by positivity : 0 ≤ B₇/7),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ B₃/3),← ENNReal.ofReal_mul hBe]
  have h₇eq : ENNReal.ofReal (B₇*J)*ENNReal.ofReal (1/7) = ENNReal.ofReal (B₇/7*J) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hB₇ hJ)]
    congr 1
    ring
  have h₃eq : ENNReal.ofReal (B₃*J)*ENNReal.ofReal (1/3) = ENNReal.ofReal (B₃/3*J) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hB₃ hJ)]
    congr 1
    ring
  rw [h₇eq,h₃eq]

end YauGap.Moving
