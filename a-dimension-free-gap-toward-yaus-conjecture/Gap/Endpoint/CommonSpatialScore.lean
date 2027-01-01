module

public import Gap.Endpoint.CommonMovingScore
public import Gap.Moving.ActualMovingGradient
public import Gap.Moving.ActualMovingLap

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace Moving Geometry Heat Selection
open scoped Topology InnerProductSpace ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Spatial log-gradient control for a component with the actual common
weight correction. -/
theorem common_component_grad_sq_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := commonComponentMovingDensity hn p h hε b u q
    ‖gradS (H t) x‖^2 ≤ 32 * H t x * (deriv (fun r => H r x) t + (201/400)*H t x/t) := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := commonAuxiliaryCorrectionCoeff ε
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
  let H := commonComponentMovingDensity hn p h hε b u q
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
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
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
  let B := deriv (fun r => H r x) t + (201/400)*H t x/t
  have hscore := (common_component_moving_normal_score hn p h hs hε hb hM u q hq hu ht htU hx).2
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

theorem common_component_lap_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := commonComponentMovingDensity hn p h hε b u q
    |lapS (H t) x| ≤ deriv (fun r => H r x) t + (5/4)*H t x/t := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := commonAuxiliaryCorrectionCoeff ε
  let θ := ε^2
  have hθ : 0 < θ := pow_pos hε _
  have hθt : 0 < θ-2*t := by dsimp [θ]; linarith
  let f := |weightedH2Value p q|
  have hf : 0 ≤ f := abs_nonneg _
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hy hqy
    exact hy.trans_le hqy
  let G := fun r => intrinsicAuxiliaryGraph hn p h hθ f r
  let W := obstacleWeight b (weightedH2Value p u)
  let R := fun r => auxiliaryQuartic C r p (G r)
  let Ew := obstacleRelativeEnergy b p A u
  let Er := auxiliaryQuartic_E C t p A (G t)
  let Rt := auxiliaryQuartic_dot C t p h (G t)
  let H := commonComponentMovingDensity hn p h hε b u q
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  have hGM := intrinsicAuxiliaryGraph_le_const hn p h hθ t M hfM
  have hW := obstacleWeight_integrable p h u b M huM
  have hR : Integrable (R t) τ := (obstacleWeight_integrable p h (G t) 0 M hGM).const_mul _
  have hC : 0 ≤ C := by unfold C commonAuxiliaryCorrectionCoeff; positivity
  let Wlp := (obstacleWeight_memLp p h u b M huM).toLp W
  have hWlp : Wlp =ᵐ[τ] W := (obstacleWeight_memLp p h u b M huM).coeFn_toLp
  have hHd := moving_heat_density_hasDerivAt hn p h hθ hM hf hfM Wlp C ht hθt hx
  change HasDerivAt (fun r => stressHeatApply τ (Wlp+R r) r x)
    (stressHeatApply τ Rt t x + ∫ y, lapS (kernel n t x) y * (Wlp+R t) y ∂τ) t at hHd
  have he (r : ℝ) : stressHeatApply τ (Wlp+R r) r x = H r x := by
    apply integral_congr_ae
    filter_upwards [hWlp] with y hy
    change kernel n r x y * (Wlp y+R r y) = kernel n r x y * (W y+R r y)
    rw [hy]
  have hpair : (∫ y, lapS (kernel n t x) y * (Wlp+R t) y ∂τ) =
      ∫ y, lapS (kernel n t x) y * (W+R t) y ∂τ := by
    apply integral_congr_ae
    filter_upwards [hWlp] with y hy
    change lapS (kernel n t x) y * (Wlp y+R t y) = lapS (kernel n t x) y * (W y+R t y)
    rw [hy]
  have hLap : lapS (H t) x = ∫ y, lapS (kernel n t x) y * (W+R t) y ∂τ :=
    stressHeatApply_lap hn h ht hx (hW.add hR)
  rw [funext he,hpair,← hLap] at hHd
  have hmain := (common_component_moving_normal_score hn p h hs hε hb hM u q hq hu ht htU hx).2
  change (∫ y, normalHeatScore A t x y * (W+R t) y ∂τ) +
      (1/2)*stressHeatApply τ (Ew+Er+Rt) t x ≤ deriv (fun r => H r x) t + (201/400)*H t x/t at hmain
  have hNP : 0 ≤ ∫ y, normalHeatScore A t x y * (W+R t) y ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hAy
    exact mul_nonneg (div_nonneg (complement_pos hn hy hAy _) (kernel_positive hn ht hx hy).le)
      (add_nonneg (obstacleWeight_nonneg _ _ _) (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _))
        (obstacleWeight_nonneg _ _ _)))
  have hRt : 0 ≤ᵐ[τ] Rt := by
    filter_upwards [auxiliaryQuartic_dot_lower hn p h hθ hf hC ht] with y hy
    have hp : 0 ≤ 4/t-8/θ := by
      apply sub_nonneg.mpr
      rw [div_le_div_iff₀ hθ ht]
      linarith only [hθt]
    exact (mul_nonneg hp (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _))
      (obstacleWeight_nonneg _ _ _))).trans hy
  have hRP := stressHeatApply_nonneg hn ht hx h.2.2.1.2.1 hRt
  have hHP : 0 ≤ H t x := by
    apply stressHeatApply_nonneg hn ht hx h.2.2.1.2.1
    exact ae_of_all _ fun y => add_nonneg (obstacleWeight_nonneg _ _ _)
      (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _)) (obstacleWeight_nonneg _ _ _))
  have hRint : Integrable Rt τ := by
    obtain ⟨d,_,hd⟩ := auxiliaryQuarticLp_hasDerivAt hn p h hθ hM hf hfM C ht hθt
    exact ((Lp.memLp d).integrable (by norm_num)).congr hd
  have hEA := obstacleRelativeEnergy_integrable p h u b M huM
  have hER : Integrable Er τ :=
    (obstacleRelativeEnergy_integrable p h (G t) 0 M hGM).const_mul (C*t^4)
  have hEP : 0 ≤ stressHeatApply τ (Ew+Er) t x := by
    apply stressHeatApply_nonneg hn ht hx h.2.2.1.2.1
    filter_upwards [obstacleRelativeEnergy_nonneg p h u b,obstacleRelativeEnergy_nonneg p h (G t) 0]
      with y hy hz
    exact add_nonneg hy (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _)) hz)
  rw [stressHeatApply_add hn ht h.2.2.1.2.1 (hEA.add hER) hRint] at hmain
  have hderiv := hHd.deriv
  have hS : 0 ≤ H t x / t := div_nonneg hHP ht.le
  change |lapS (H t) x| ≤ deriv (fun r => H r x) t + (5/4)*H t x/t
  rw [abs_le']
  have hnum₁ : (201/400) * H t x/t = (201/400)*(H t x/t) := by ring
  have hnum₂ : (5/4) * H t x/t = (5/4)*(H t x/t) := by ring
  rw [hnum₁] at hmain
  rw [hnum₂]
  constructor <;> linarith only [hmain,hNP,hRP,hEP,hderiv,hS]

end YauGap.Endpoint
