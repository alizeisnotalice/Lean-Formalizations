module

public import Gap.Moving.WeakQuarticHeatGrad

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Moving

open YauGap.Geometry YauGap.Heat YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem two_source_directional_square
    {c a b H₁ H₂ E₁ E₂ N₁ N₂ B : ℝ}
    (hc : 0 ≤ c) (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂)
    (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂)
    (ha : |a| ≤ Real.sqrt H₁ * Real.sqrt E₁ + Real.sqrt H₁ * Real.sqrt N₁)
    (hb : |b| ≤ Real.sqrt H₂ * Real.sqrt E₂ + Real.sqrt H₂ * Real.sqrt N₂)
    (hB : N₁+c*N₂+(1/2)*(E₁+c*E₂) ≤ B) :
    |a+c*b|^2 ≤ 32*(H₁+c*H₂)*B := by
  have hB₀ : 0 ≤ B := (add_nonneg (add_nonneg hN₁ (mul_nonneg hc hN₂))
    (mul_nonneg (by norm_num) (add_nonneg hE₁ (mul_nonneg hc hE₂)))).trans hB
  have ineq {X Y : ℝ} (hX : X ≤ H₁+c*H₂) (hY : Y ≤ 2*B) :
      Real.sqrt X * Real.sqrt Y ≤ Real.sqrt (H₁+c*H₂) * Real.sqrt (2*B) :=
    mul_le_mul (Real.sqrt_le_sqrt hX) (Real.sqrt_le_sqrt hY) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hW₁ : Real.sqrt H₁ * Real.sqrt E₁ ≤ Real.sqrt (H₁+c*H₂) * Real.sqrt (2*B) :=
    ineq (le_add_of_nonneg_right (mul_nonneg hc hH₂)) (by nlinarith only [hB,hN₁,hE₁,
      (mul_nonneg hc hN₂),(mul_nonneg hc hE₂)])
  have hW₂ : Real.sqrt H₁ * Real.sqrt N₁ ≤ Real.sqrt (H₁+c*H₂) * Real.sqrt (2*B) :=
    ineq (le_add_of_nonneg_right (mul_nonneg hc hH₂)) (by nlinarith only [hB,hN₁,hE₁,
      (mul_nonneg hc hN₂),(mul_nonneg hc hE₂)])
  have hscale (J : ℝ) :
      c*(Real.sqrt H₂*Real.sqrt J) = Real.sqrt (c*H₂)*Real.sqrt (c*J) := by
    rw [Real.sqrt_mul hc,Real.sqrt_mul hc]
    calc _ = (Real.sqrt c)^2 * (Real.sqrt H₂*Real.sqrt J) := by rw [Real.sq_sqrt hc]
    _ = _ := by ring
  have hR₁ : c*(Real.sqrt H₂ * Real.sqrt E₂) ≤ Real.sqrt (H₁+c*H₂) * Real.sqrt (2*B) := by
    rw [hscale]
    exact ineq (le_add_of_nonneg_left hH₁) (by nlinarith only [hB,hN₁,hE₁,
      (mul_nonneg hc hN₂),(mul_nonneg hc hE₂)])
  have hR₂ : c*(Real.sqrt H₂ * Real.sqrt N₂) ≤ Real.sqrt (H₁+c*H₂) * Real.sqrt (2*B) := by
    rw [hscale]
    exact ineq (le_add_of_nonneg_left hH₁) (by nlinarith only [hB,hN₁,hE₁,
      (mul_nonneg hc hN₂),(mul_nonneg hc hE₂)])
  have hTri : |a+c*b| ≤ |a|+c*|b| := by
    simpa only [abs_mul,abs_of_nonneg hc] using abs_add_le a (c*b)
  have hTrip := mul_le_mul_of_nonneg_left hb hc
  have hT : |a+c*b| ≤ 4*(Real.sqrt (H₁+c*H₂)*Real.sqrt (2*B)) := by
    linarith only [hTri,hTrip,ha,hW₁,hW₂,hR₁,hR₂]
  have hSq := pow_le_pow_left₀ (abs_nonneg _) hT 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (add_nonneg hH₁ (mul_nonneg hc hH₂)),
    Real.sq_sqrt (by positivity)] at hSq
  nlinarith only [hSq]

/-- Dimension-independent spatial bound for the actual raw heat density. -/
theorem actual_moving_density_grad_sq_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p h hε b u q
    ‖gradS (H t) x‖^2 ≤ 32 * H t x * (deriv (fun r => H r x) t + (5/8)*H t x/t) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := auxiliaryCorrectionCoeff ε
  let c := C*t^4
  let θ := ε^2
  have hθ : 0 < θ := pow_pos hε _
  have hθt : 0 < θ-2*t := by dsimp [θ]; linarith
  let f := |weightedH2Value p q|
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hy hqy
    exact hy.trans_le hqy
  let G := intrinsicAuxiliaryGraph hn p h hθ f t
  let W := obstacleWeight b (weightedH2Value p u)
  let Q := obstacleWeight 0 (weightedH2Value p G)
  let H := actualMovingDensity hn p h hε b u q
  let N := fun L : Amb n → ℝ => ∫ y, normalHeatScore A t x y * L y ∂τ
  let P := fun L : Amb n → ℝ => stressHeatApply τ L t x
  let Ew := obstacleRelativeEnergy b p A u
  let Eq := obstacleRelativeEnergy 0 p A G
  let Rt := auxiliaryQuartic_dot C t p h G
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  have hGM := intrinsicAuxiliaryGraph_le_const hn p h hθ t M hfM
  have hWi : Integrable W τ := obstacleWeight_integrable p h u b M huM
  have hQi : Integrable Q τ := obstacleWeight_integrable p h G 0 M hGM
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
  have hc : 0 ≤ c := mul_nonneg hC (pow_nonneg ht.le _)
  have hRt : 0 ≤ᵐ[τ] Rt := by
    filter_upwards [auxiliaryQuartic_dot_lower hn p h hθ hf hC ht] with y hy
    have hp : 0 ≤ 4/t-8/θ := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hθ ht]
      linarith only [hθt]
    exact (mul_nonneg hp (mul_nonneg hc (obstacleWeight_nonneg _ _ _))).trans hy
  have hRti : Integrable Rt τ := by
    obtain ⟨d,_,hd⟩ := auxiliaryQuarticLp_hasDerivAt hn p h hθ hM hf hfM C ht hθt
    exact ((Lp.memLp d).integrable (by norm_num)).congr hd
  have hRtP : 0 ≤ P Rt := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 hRt
  have hW₀ : 0 ≤ᵐ[τ] W := ae_of_all _ (fun y => obstacleWeight_nonneg _ _ _)
  have hQ₀ : 0 ≤ᵐ[τ] Q := ae_of_all _ (fun y => obstacleWeight_nonneg _ _ _)
  have hPW := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 hW₀
  have hPQ := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 hQ₀
  have hEW := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 (obstacleRelativeEnergy_nonneg p h u b)
  have hEQ := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 (obstacleRelativeEnergy_nonneg p h G 0)
  have hN₀ (w : Amb n → ℝ) (hw : 0 ≤ᵐ[τ] w) : 0 ≤ N w := by
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1,hw] with y hy hAy hwy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn ht hx hy).le) hwy
  have hQi' : Integrable (c • Q) τ := hQi.const_mul c
  have hHadd (y : Amb n) : H t y =
      stressHeatApply τ W t y + c * stressHeatApply τ Q t y := by
    change stressHeatApply τ (W+c • Q) t y = _
    rw [stressHeatApply_add hn ht h.2.2.1.2.1 hWi hQi',stressHeatApply_smul]
  have hNadd : N (W+c • Q) = N W+c*N Q := by
    have hI := integral_add (normalHeatScore_integrable_mul hn h ht hx hWi)
      ((normalHeatScore_integrable_mul hn h ht hx hQi).const_mul c)
    change (∫ y, normalHeatScore A t x y * (W y+c*Q y) ∂τ) = _
    simp only [mul_add, mul_left_comm (normalHeatScore A t x _)] at *
    rw [hI, integral_const_mul]
  have hEi : Integrable Ew τ := obstacleRelativeEnergy_integrable p h u b M huM
  have hEqi : Integrable Eq τ := obstacleRelativeEnergy_integrable p h G 0 M hGM
  have hEqi' : Integrable (c • Eq) τ := hEqi.const_mul c
  have hPE : P (Ew+c • Eq+Rt) = P Ew+c*P Eq+P Rt := by
    dsimp only [P]
    rw [stressHeatApply_add hn ht h.2.2.1.2.1 (hEi.add hEqi') hRti,
      stressHeatApply_add hn ht h.2.2.1.2.1 hEi hEqi',stressHeatApply_smul]
  let B := deriv (fun r => H r x) t + (5/8)*H t x/t
  have hscore := (actual_moving_normal_score hn p h hs hε hb hM u q hq hu ht htU hx).2
  change N (W+c • Q)+(1/2)*P (Ew+c • Eq+Rt) ≤ B at hscore
  rw [hNadd,hPE] at hscore
  have hbudget : N W+c*N Q+(1/2)*(P Ew+c*P Eq) ≤ B := by linarith only [hscore,hRtP]
  have hB : 0 ≤ B := (add_nonneg (add_nonneg (hN₀ W hW₀) (mul_nonneg hc (hN₀ Q hQ₀)))
    (mul_nonneg (by norm_num) (add_nonneg hEW (mul_nonneg hc hEQ)))).trans hbudget
  let g := gradS (H t) x
  change ‖g‖^2 ≤ 32*H t x*B
  by_cases hg : g = 0
  · rw [hg,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),hHadd]
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hPW (mul_nonneg hc hPQ))) hB
  have hg0 : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let v := ‖g‖⁻¹ • g
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖g‖⁻¹ • g from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg0),
      inv_mul_cancel₀ hg0.ne']
  have hxg : ⟪x,g⟫_ℝ = 0 := (real_inner_comm _ _).trans (proj_tangent hn hx _)
  have hxv : ⟪x,v⟫_ℝ = 0 := by
    rw [show v = ‖g‖⁻¹ • g from rfl, real_inner_smul_right,hxg,mul_zero]
  let a := (n : ℝ)⁻¹ • x
  let S := planeKilling a v
  obtain ⟨hSx,hS⟩ := planeKilling_radius_direction hn hx hv hxv
  have hvF : fderiv ℝ (H t) x (S x) = ‖g‖ := by
    change S x = v at hSx
    rw [hSx, ← inner_gradS_tangent hxv]
    change ⟪‖g‖⁻¹ • g,g⟫_ℝ = ‖g‖
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,inv_mul_cancel₀ hg0.ne',one_mul]
  have hFW := stressHeatApply_hasFDerivAt hn h ht hWi x
  have hFQ := stressHeatApply_hasFDerivAt hn h ht hQi x
  have hFH := (hFW.add (hFQ.const_smul c)).congr_of_eventuallyEq (Filter.Eventually.of_forall hHadd)
  have hsW := weak_quartic_directional_bound hn p h u b M huM ht hx a v hS
  have hsQ := weak_quartic_directional_bound hn p h G 0 M hGM ht hx a v hS
  have hsq := two_source_directional_square hc hPW hPQ hEW hEQ (hN₀ W hW₀) (hN₀ Q hQ₀)
    hsW hsQ hbudget
  have he : fderiv ℝ (H t) x (S x) =
      fderiv ℝ (fun z => stressHeatApply τ W t z) x (S x) +
        c*fderiv ℝ (fun z => stressHeatApply τ Q t z) x (S x) := by
    rw [hFH.fderiv,hFW.fderiv,hFQ.fderiv]
    rfl
  rw [← he,hvF,abs_of_nonneg hg0.le] at hsq
  rwa [hHadd]

end YauGap.Moving
