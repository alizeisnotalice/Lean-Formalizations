module

public import Gap.Moving.ActualMovingScore

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Moving Selection Geometry Heat
open scoped Topology InnerProductSpace ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {τ : Measure (Amb n)} {x : Amb n} {t : ℝ}

/-- Quartic absorption using the smaller coefficient in (M:5). -/
theorem common_quartic_heat_absorption {z d l c : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hl : 0 < l) (hc : 0 ≤ c) :
    4 * z^3 * (c*d) ≤ z^4 / (400*l) + (4*1600^3*c^4) * l^3*d^4 := by
  by_cases h : 1600*l*(c*d) ≤ z
  · have hfirst : 4 * z^3 * (c*d) ≤ z^4 / (400*l) := by
      rw [le_div_iff₀ (by positivity : 0 < 400*l)]
      have he := mul_le_mul_of_nonneg_right h (pow_nonneg hz 3)
      nlinarith only [he]
    exact hfirst.trans (le_add_of_nonneg_right (by positivity))
  · have hp := pow_le_pow_left₀ hz (le_of_not_ge h) 3
    have he := mul_le_mul_of_nonneg_right hp (mul_nonneg (show (0 : ℝ) ≤ 4 by norm_num) (mul_nonneg hc hd))
    have hfirst : 4 * z^3 * (c*d) ≤ (4*1600^3*c^4) * l^3*d^4 := by nlinarith only [he]
    exact hfirst.trans (le_add_of_nonneg_left (by positivity))

theorem common_obstacle_stress_expression_upper (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) {l : ℝ}
    (hl : 0 < l) (hlU : l ≤ ε^2/32) (u q : RoundDomain n)
    (hu : ∀ᵐ x ∂weighted ρ, max
      (obstacleY p h ε u x - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) x)
      (obstacleZ p h s ε u x - obstacleZ p h s ε q x) = 0) :
    let G := weightedH2Value p (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l)
    let W := obstacleWeight b (weightedH2Value p u)
    ∀ᵐ x ∂weighted ρ, obstacleStressExpression b p h u x ≤
      W x / (400*l) + (4*1600^3*(Real.exp 2 / ε)^4) * l^3 * (G x)^4 -
        (3/4) * (⟪A x (obstacleWeightedGrad b p u x), obstacleWeightedGrad b p u x⟫_ℝ / W x) := by
  dsimp only
  let G := weightedH2Value p (intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| l)
  have hG : 0 ≤ G := intrinsicAuxiliaryGraph_nonneg hn p h (pow_pos hε 2) (abs_nonneg _) l
  filter_upwards [heat_obstacle_active_L_le hn p h hε hb hl.le hlU u q hu,
    (Lp.coeFn_nonneg G).mpr hG] with x hx hGx
  rw [obstacleWeightedGrad_score]
  by_cases hactive : b < weightedH2Value p u x
  · have he := mul_le_mul_of_nonneg_left (hx hactive)
      (show 0 ≤ 4 * (max (weightedH2Value p u x-b) 0)^3 by positivity)
    have hf := common_quartic_heat_absorption (le_max_right (weightedH2Value p u x-b) 0) hGx hl
      (div_nonneg (Real.exp_pos 2).le hε.le)
    unfold obstacleStressExpression obstacleWeight
    change _ ≤ _ + (4*1600^3*(Real.exp 2 / ε)^4) * l^3 * (G x)^4 - _
    nlinarith only [he,hf]
  · have hz : max (weightedH2Value p u x-b) 0 = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt hactive))
    simp only [obstacleStressExpression, obstacleWeight, hz, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (3 : ℕ) ≠ 0), zero_pow (by decide : (4 : ℕ) ≠ 0),
      mul_zero, zero_mul, zero_div, zero_add, sub_zero]
    positivity

/-- Actual positive-kernel score budget with the common-weight coefficient. -/
theorem common_moving_normal_score_budget (hn : 0 < n) (ht : 0 < t) (hx : ‖x‖ = Real.sqrt n)
    (hτ : IsStress τ A) (hA : Continuous A)
    {W R Lw Lr Ew Er Rt : Amb n → ℝ}
    (hWi : Integrable W τ) (hRi : Integrable R τ) (hLwi : Integrable Lw τ) (hLri : Integrable Lr τ)
    (hEwi : Integrable Ew τ) (hEri : Integrable Er τ) (hRti : Integrable Rt τ)
    (hWp : 0 ≤ᵐ[τ] W) (hRp : 0 ≤ᵐ[τ] R) (hEwp : 0 ≤ᵐ[τ] Ew)
    (hErp : 0 ≤ᵐ[τ] Er)
    (hW : ∀ᵐ y ∂τ, Lw y ≤ W y/(400*t) + R y/t - (3/4)*Ew y)
    (hR : ∀ᵐ y ∂τ, Rt y - Lr y ≥ Rt y/2 + 2*R y/t + (3/4)*Er y)
    (hGreen : (∫ y, Lop A (kernel n t x) y * (W+R) y ∂τ) =
      stressHeatApply τ (Lw+Lr) t x) :
    (∫ y, normalHeatScore A t x y * (W+R) y ∂τ) +
        (1/2) * stressHeatApply τ (Ew+Er+Rt) t x ≤
      deriv (fun r => stressHeatApply τ (W+R) r x) t +
        stressHeatApply τ Rt t x + (201/400) * stressHeatApply τ (W+R) t x / t := by
  let P := fun f : Amb n → ℝ => stressHeatApply τ f t x
  have hFp : 0 ≤ᵐ[τ] (W+R) := by
    filter_upwards [hWp,hRp] with y hw hr
    exact add_nonneg hw hr
  have hscore := integrated_normalHeatScore_le hn ht hx hτ hA (hWi.add hRi) hFp
  rw [hGreen] at hscore
  let Z := (1/(400*t)) • W + (1/2 : ℝ) • Rt + (-(3/4 : ℝ)) • Ew + (-(3/4 : ℝ)) • Er
  have hWi' : Integrable ((1/(400*t)) • W) τ := hWi.const_mul _
  have hRti' : Integrable ((1/2 : ℝ) • Rt) τ := hRti.const_mul _
  have hEwi' : Integrable ((-(3/4 : ℝ)) • Ew) τ := hEwi.const_mul _
  have hEri' : Integrable ((-(3/4 : ℝ)) • Er) τ := hEri.const_mul _
  have hZi : Integrable Z τ := ((hWi'.add hRti').add hEwi').add hEri'
  have hLP : P (Lw+Lr) ≤ P Z := by
    apply stressHeatApply_mono hn ht hx hτ.2.1 (hLwi.add hLri) hZi
    filter_upwards [hW,hR,hRp] with y hw hr hrp
    change Lw y + Lr y ≤ (1/(400*t))*W y + (1/2)*Rt y + (-(3/4))*Ew y + (-(3/4))*Er y
    have hh : 0 ≤ R y/t := div_nonneg hrp ht.le
    rw [one_div, mul_comm ((400*t)⁻¹), ← div_eq_mul_inv]
    rw [mul_div_assoc] at hr
    linarith only [hw,hr,hh]
  have hZP : P Z =
      (1/(400*t)) * P W + (1/2)*P Rt - (3/4)*P Ew - (3/4)*P Er := by
    dsimp only [Z,P]
    rw [stressHeatApply_add hn ht hτ.2.1 ((hWi'.add hRti').add hEwi') hEri',
      stressHeatApply_add hn ht hτ.2.1 (hWi'.add hRti') hEwi',
      stressHeatApply_add hn ht hτ.2.1 hWi' hRti']
    simp only [stressHeatApply_smul]
    ring
  have hEP : P (Ew+Er+Rt) = P Ew + P Er + P Rt := by
    dsimp only [P]
    rw [stressHeatApply_add hn ht hτ.2.1 (hEwi.add hEri) hRti,
      stressHeatApply_add hn ht hτ.2.1 hEwi hEri]
  have hFR : P (W+R) = P W + P R := stressHeatApply_add hn ht hτ.2.1 hWi hRi
  have hE0 : 0 ≤ P Ew := stressHeatApply_nonneg hn ht hx hτ.2.1 hEwp
  have hE1 : 0 ≤ P Er := stressHeatApply_nonneg hn ht hx hτ.2.1 hErp
  have hR0 : 0 ≤ P R := stressHeatApply_nonneg hn ht hx hτ.2.1 hRp
  have hR0' : 0 ≤ P R / t := div_nonneg hR0 ht.le
  rw [hZP] at hLP
  change _ + (1/2)*P (Ew+Er+Rt) ≤ _ + P Rt + (201/400)*P (W+R)/t
  change _ ≤ _ + P (Lw+Lr) + P (W+R)/(2*t) at hscore
  rw [hEP,hFR]
  rw [hFR] at hscore
  have hnum1 : (1/(400*t)) * P W = (P W/t)/400 := by ring
  have hnum2 : (P W+P R)/(2*t) = (P W/t + P R/t)/2 := by ring
  have hnum3 : (201/400)*(P W+P R)/t = (201/400)*(P W/t + P R/t) := by ring
  rw [hnum1] at hLP
  rw [hnum2] at hscore
  rw [hnum3]
  linarith only [hLP,hscore,hE0,hE1,hR0']

def commonAuxiliaryCorrectionCoeff (ε : ℝ) : ℝ := 4*1600^3*(Real.exp 2 / ε)^4

/-- The uncapped density of the two original sources at scalar heat time. -/
def commonComponentMovingDensity (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) (u q : RoundDomain n) (r : ℝ) (x : Amb n) : ℝ :=
  let W := obstacleWeight b (weightedH2Value p u)
  let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
  let R := auxiliaryQuartic (commonAuxiliaryCorrectionCoeff ε) r p G
  stressHeatApply (weighted ρ) (W + R) r x

/-- The normal-score and dissipation estimate (7.6) for the actual
heat-defined obstacle and its quartic auxiliary correction. -/
theorem common_component_moving_normal_score (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n)
    (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let C := commonAuxiliaryCorrectionCoeff ε
    let G := fun r => intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| r
    let W := obstacleWeight b (weightedH2Value p u)
    let R := fun r => auxiliaryQuartic C r p (G r)
    let Ew := obstacleRelativeEnergy b p A u
    let Er := auxiliaryQuartic_E C t p A (G t)
    let Rt := auxiliaryQuartic_dot C t p h (G t)
    let H := fun r => commonComponentMovingDensity hn p h hε b u q r x
    (DifferentiableAt ℝ H t ∧ (-(201/400) * H t / t ≤ deriv H t)) ∧
      ((∫ y, normalHeatScore A t x y * (W+R t) y ∂weighted ρ) +
        (1/2) * stressHeatApply (weighted ρ) (Ew+Er+Rt) t x ≤
          deriv H t + (201/400) * H t / t) := by
  dsimp only
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := commonAuxiliaryCorrectionCoeff ε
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
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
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
  have hW : ∀ᵐ y ∂τ, Lw y ≤ W y/(400*t) + R t y/t - (3/4)*Ew y := by
    filter_upwards [common_obstacle_stress_expression_upper hn p h hε hb ht htU u q hu,hGpos] with y hy hGy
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
  have hbudget := common_moving_normal_score_budget hn ht hx h.2.2.1 h.2.1.continuous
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
    stressHeatApply τ Rt t x + (201/400)*H t/t at hbudget
  rw [show deriv (fun r => stressHeatApply τ (W+R t) r x) t =
    ∫ y, lapS (kernel n t x) y * (W+R t) y ∂τ from hstat] at hbudget
  have hscore :
      (∫ y, normalHeatScore A t x y * (W+R t) y ∂τ) +
        (1/2)*stressHeatApply τ (Ew+Er+Rt) t x ≤ deriv H t + (201/400)*H t/t := by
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
  have hlow : -(201/400) * H t / t ≤ deriv H t := by
    have hsum : 0 ≤ deriv H t + (201/400)*H t/t :=
      (add_nonneg hN0 (mul_nonneg (by norm_num) hEP)).trans hscore
    rw [show -(201/400)*H t/t = -((201/400)*H t/t) by ring]
    exact neg_le_iff_add_nonneg.mpr hsum
  exact ⟨⟨hHd.differentiableAt, hlow⟩,hscore⟩

end YauGap.Endpoint
