module

public import Gap.Moving.AuxiliaryQuarticTime
public import Gap.Moving.MovingScoreBudget

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Selection YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

def obstacleRelativeEnergy (b : ℝ) (p : RoundDensityBounds ρ) (A : Amb n → End n)
    (u : RoundDomain n) (x : Amb n) : ℝ :=
  ⟪A x (obstacleWeightedGrad b p u x), obstacleWeightedGrad b p u x⟫_ℝ /
    obstacleWeight b (weightedH2Value p u) x

theorem obstacleRelativeEnergy_integrable (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b B : ℝ) (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) :
    Integrable (obstacleRelativeEnergy b p A u) (weighted ρ) := by
  have hform : obstacleRelativeEnergy b p A u = fun x =>
      16 * posPow 2 (weightedH2Value p u x-b) *
        ⟪A x (roundH2Gradient u x),roundH2Gradient u x⟫_ℝ :=
    funext fun x => obstacleWeightedGrad_score b p u x
  rw [hform]
  exact obstacle_posPow_integrable_mul p u b B hu 2 16 (roundGraph_stressEnergy_integrable p h u)

theorem obstacleRelativeEnergy_nonneg (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b : ℝ) : 0 ≤ᵐ[weighted ρ] obstacleRelativeEnergy b p A u := by
  filter_upwards [h.2.2.1.2.2.2.1] with x hx
  change 0 ≤ obstacleRelativeEnergy b p A u x
  rw [obstacleRelativeEnergy, obstacleWeightedGrad_score]
  have := hx.2.2.1 (roundH2Gradient u x)
  positivity

theorem obstacleWeight_memLp (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (u : RoundDomain n) (b B : ℝ) (hu : ∀ᵐ x ∂weighted ρ, weightedH2Value p u x ≤ B) :
    MemLp (obstacleWeight b (weightedH2Value p u)) 2 (weighted ρ) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have he : AEStronglyMeasurable (obstacleWeight b (weightedH2Value p u)) (weighted ρ) :=
    (continuous_posPow 4).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (weightedH2Value p u)).sub aestronglyMeasurable_const)
  apply MemLp.of_bound he (posPow 4 (B-b))
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (obstacleWeight_nonneg _ _ _)]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub_right hx _) le_rfl) _

/-- The actual cutoff correction coefficient used to absorb the quartic
source. It is numerical for each fixed obstacle parameter. -/
def auxiliaryCorrectionCoeff (ε : ℝ) : ℝ := 4*32^3*(Real.exp 2 / ε)^4

/-- The uncapped density of the two original sources at scalar heat time. -/
def actualMovingDensity (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (u q : RoundDomain n) (r : ℝ) (x : Amb n) : ℝ :=
  let W := obstacleWeight b (weightedH2Value p u)
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
  let R := auxiliaryQuartic (auxiliaryCorrectionCoeff ε) r p G
  stressHeatApply (weighted ρ) (W + R) r x

/-- The normal-score and dissipation estimate (7.6) for the actual
heat-defined obstacle and its quartic auxiliary correction. -/
theorem actual_moving_normal_score (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let C := auxiliaryCorrectionCoeff ε
    let G := fun r => intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
    let W := obstacleWeight b (weightedH2Value p u)
    let R := fun r => auxiliaryQuartic C r p (G r)
    let Ew := obstacleRelativeEnergy b p A u
    let Er := auxiliaryQuartic_E C t p A (G t)
    let Rt := auxiliaryQuartic_dot C t p h (G t)
    let H := fun r => actualMovingDensity hn p h hε b u q r x
    (DifferentiableAt ℝ H t ∧ (-(5/8) * H t / t ≤ deriv H t)) ∧
      ((∫ y, normalHeatScore A t x y * (W+R t) y ∂weighted ρ) +
        (1/2) * stressHeatApply (weighted ρ) (Ew+Er+Rt) t x ≤
          deriv H t + (5/8) * H t / t) := by
  dsimp only
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := auxiliaryCorrectionCoeff ε
  let θ := ε^2
  have hθ : 0 < θ := pow_pos hε _
  have hθt : 0 < θ-2*t := by dsimp [θ]; linarith
  let f := |weightedH2Value p q|
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hf' hq'
    exact hf'.trans_le hq'
  let G := fun r => intrinsicAuxiliaryGraph hn p h hθ f r
  let W := obstacleWeight b (weightedH2Value p u)
  let R := fun r => auxiliaryQuartic C r p (G r)
  let Ew := obstacleRelativeEnergy b p A u
  let Er := auxiliaryQuartic_E C t p A (G t)
  let Rt := auxiliaryQuartic_dot C t p h (G t)
  let Lw := obstacleStressExpression b p h u
  let Lr := auxiliaryQuartic_L C t p h (G t)
  let H := fun r => stressHeatApply τ (W+R r) r x
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu, hq] with y h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hGM : ∀ᵐ y ∂τ, weightedH2Value p (G t) y ≤ M :=
    intrinsicAuxiliaryGraph_le_const hn p h hθ t M hfM
  have hGpos : ∀ᵐ y ∂τ, 0 ≤ weightedH2Value p (G t) y :=
    (Lp.coeFn_nonneg _).mpr (intrinsicAuxiliaryGraph_nonneg hn p h hθ hf t)
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hWi : Integrable W τ := obstacleWeight_integrable p h u b M huM
  have hRi : Integrable (R t) τ := (obstacleWeight_integrable p h (G t) 0 M hGM).const_mul (C*t^4)
  have hLwi : Integrable Lw τ := obstacleStressExpression_integrable p h u b M huM
  have hLri : Integrable Lr τ := (obstacleStressExpression_integrable p h (G t) 0 M hGM).const_mul (C*t^4)
  have hEwi : Integrable Ew τ := obstacleRelativeEnergy_integrable p h u b M huM
  have hEri : Integrable Er τ := (obstacleRelativeEnergy_integrable p h (G t) 0 M hGM).const_mul (C*t^4)
  obtain ⟨d,_,hd⟩ := auxiliaryQuarticLp_hasDerivAt hn p h hθ hM hf hfM C ht hθt
  have hRti : Integrable Rt τ := ((Lp.memLp d).integrable (by norm_num)).congr hd
  have hWp : 0 ≤ᵐ[τ] W := ae_of_all _ (fun y => obstacleWeight_nonneg _ _ y)
  have hRp : 0 ≤ᵐ[τ] (R t) := ae_of_all _ (fun y => mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _))
    (obstacleWeight_nonneg _ _ y))
  have hEwp : 0 ≤ᵐ[τ] Ew := obstacleRelativeEnergy_nonneg p h u b
  have hErp : 0 ≤ᵐ[τ] Er := by
    filter_upwards [obstacleRelativeEnergy_nonneg p h (G t) 0] with y hy
    exact mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _)) hy
  have hW : ∀ᵐ y ∂τ, Lw y ≤ W y/(8*t) + R t y/t - (3/4)*Ew y := by
    filter_upwards [obstacle_stress_expression_upper hn p h hε hb ht htU u q hu,hGpos] with y hy hGy
    have he : R t y/t = C*t^3*(weightedH2Value p (G t) y)^4 := by
      dsimp [R,auxiliaryQuartic,obstacleWeight]
      rw [sub_zero,max_eq_left hGy]
      field_simp
    rw [he]
    exact hy
  have hR : ∀ᵐ y ∂τ, Rt y - Lr y ≥ Rt y/2 + 2*R t y/t + (3/4)*Er y := by
    apply ae_of_all
    intro y
    have he := auxiliaryQuartic_identity p h C t ht (G t) y
    change Rt y - Lr y = (1/2)*Rt y+ 2/t*R t y + (3/4)*Er y at he
    rw [he]
    ring_nf
    exact le_rfl
  have hK : ContDiff ℝ ∞ (kernel n t x) := (series_smooth hn 0 0 ht).comp (coord_smooth x)
  have hLW := obstacleStressExpression_test hn p h u b M huM hK
  have hLR := auxiliaryQuartic_weakGreen hn p h C t (G t) M hGM hK
  obtain ⟨B,hB⟩ := norm_ae_bounded_round h.2.2.1.2.1
    (continuous_Lop h.2.1.continuous hK).continuousOn
  have hGreen : (∫ y, Lop A (kernel n t x) y * (W+R t) y ∂τ) =
      stressHeatApply τ (Lw+Lr) t x := by
    rw [stressHeatApply_add hn ht h.2.2.1.2.1 hLwi hLri]
    have he := integral_add
      (hWi.bdd_mul (continuous_Lop h.2.1.continuous hK).aestronglyMeasurable hB)
      (hRi.bdd_mul (continuous_Lop h.2.1.continuous hK).aestronglyMeasurable hB)
    simp only [← mul_add] at he
    change (∫ y, Lop A (kernel n t x) y * (W y + R t y) ∂τ) = _
    rw [he]
    have hLW' : (∫ y, Lop A (kernel n t x) y * W y ∂τ) = stressHeatApply τ Lw t x := by
      simpa only [W,Lw,stressHeatApply,mul_comm] using hLW
    have hLR' : (∫ y, Lop A (kernel n t x) y * R t y ∂τ) = stressHeatApply τ Lr t x := by
      simpa only [R,Lr,stressHeatApply,mul_comm] using hLR
    rw [hLW', hLR']
  have hbudget := moving_normal_score_budget hn ht hx h.2.2.1 h.2.1.continuous
    hWi hRi hLwi hLri hEwi hEri hRti hWp hRp hEwp hErp hW hR hGreen
  let Wlp := (obstacleWeight_memLp p h u b M huM).toLp W
  have hWlp : Wlp =ᵐ[τ] W := (obstacleWeight_memLp p h u b M huM).coeFn_toLp
  have hHd := moving_heat_density_hasDerivAt hn p h hθ hM hf hfM Wlp C ht hθt hx
  change HasDerivAt (fun r => stressHeatApply τ (Wlp + R r) r x)
    (stressHeatApply τ Rt t x + ∫ y, lapS (kernel n t x) y * (Wlp + R t) y ∂τ) t at hHd
  have hpair : (∫ y, lapS (kernel n t x) y * (Wlp + R t) y ∂τ) =
      ∫ y, lapS (kernel n t x) y * (W + R t) y ∂τ :=
    integral_congr_ae (hWlp.mono fun y hy => by
      change lapS (kernel n t x) y * (Wlp y + R t y) = lapS (kernel n t x) y * (W y + R t y)
      rw [hy])
  rw [hpair] at hHd
  have he : (fun r => stressHeatApply τ (Wlp + R r) r x) = H := by
    funext r
    apply integral_congr_ae
    filter_upwards [hWlp] with y hy
    change kernel n r x y * (Wlp y + R r y) = kernel n r x y * (W y + R r y)
    rw [hy]
  rw [he] at hHd
  have hstat := (heat_integral_hasDerivAt hn ht hx h.2.2.1.2.1 (hWi.add hRi)).deriv
  change _ ≤ deriv (fun r => stressHeatApply τ (W+R t) r x) t +
    stressHeatApply τ Rt t x + (5/8)*H t/t at hbudget
  rw [show deriv (fun r => stressHeatApply τ (W+R t) r x) t =
    ∫ y, lapS (kernel n t x) y * (W+R t) y ∂τ from hstat] at hbudget
  have hscore :
      (∫ y, normalHeatScore A t x y * (W+R t) y ∂τ) +
        (1/2)*stressHeatApply τ (Ew+Er+Rt) t x ≤ deriv H t + (5/8)*H t/t := by
    rw [hHd.deriv]
    linarith only [hbudget]
  have hN0 : 0 ≤ ∫ y, normalHeatScore A t x y * (W+R t) y ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1,hWp,hRp] with y hy hAy hWy hRy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn ht hx hy).le)
      (add_nonneg hWy hRy)
  have hRt0 : 0 ≤ᵐ[τ] Rt := by
    filter_upwards [auxiliaryQuartic_dot_lower hn p h hθ hf hC ht,hRp] with y hy hRy
    have he : 0 ≤ 4/t-8/θ := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hθ ht]
      linarith only [hθt]
    exact (mul_nonneg he hRy).trans hy
  have hEP : 0 ≤ stressHeatApply τ (Ew+Er+Rt) t x := by
    apply stressHeatApply_nonneg hn ht hx h.2.2.1.2.1
    filter_upwards [hEwp,hErp,hRt0] with y hw hr ht'
    exact add_nonneg (add_nonneg hw hr) ht'
  have hlow : -(5/8) * H t / t ≤ deriv H t := by
    have hsum : 0 ≤ deriv H t + (5/8)*H t/t :=
      (add_nonneg hN0 (mul_nonneg (by norm_num) hEP)).trans hscore
    rw [show -(5/8)*H t/t = -((5/8)*H t/t) by ring]
    exact neg_le_iff_add_nonneg.mpr hsum
  exact ⟨⟨hHd.differentiableAt, hlow⟩,hscore⟩

end YauGap.Moving
