module

public import Gap.Moving.ActualMovingScore
public import Gap.Moving.KernelSpatialTransport

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology ContDiff

namespace YauGap.Moving

open YauGap.Heat YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual round Laplacian remainder in the raw scale estimate (7.6). -/
theorem actual_moving_density_evolution (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p h hε b u q
    let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q| t
    let Rt := auxiliaryQuartic_dot (auxiliaryCorrectionCoeff ε) t p h G
    HasDerivAt (fun r => H r x) (stressHeatApply (weighted ρ) Rt t x+lapS (H t) x) t ∧
      |lapS (H t) x| ≤ deriv (fun r => H r x) t + (5/4)*H t x/t := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let τ := weighted ρ
  let C := auxiliaryCorrectionCoeff ε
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
  let H := actualMovingDensity hn p h hε b u q
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  have hGM := intrinsicAuxiliaryGraph_le_const hn p h hθ t M hfM
  have hW := obstacleWeight_integrable p h u b M huM
  have hR : Integrable (R t) τ := (obstacleWeight_integrable p h (G t) 0 M hGM).const_mul _
  have hC : 0 ≤ C := by unfold C auxiliaryCorrectionCoeff; positivity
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
  have hmain := (actual_moving_normal_score hn p h hs hε hb hM u q hq hu ht htU hx).2
  change (∫ y, normalHeatScore A t x y * (W+R t) y ∂τ) +
      (1/2)*stressHeatApply τ (Ew+Er+Rt) t x ≤ deriv (fun r => H r x) t + (5/8)*H t x/t at hmain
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
  refine ⟨hHd,?_⟩
  change |lapS (H t) x| ≤ deriv (fun r => H r x) t + (5/4)*H t x/t
  rw [abs_le']
  have hnum₁ : (5/8) * H t x/t = (5/8)*(H t x/t) := by ring
  have hnum₂ : (5/4) * H t x/t = (5/4)*(H t x/t) := by ring
  rw [hnum₁] at hmain
  rw [hnum₂]
  constructor <;> linarith only [hmain,hNP,hRP,hEP,hderiv,hS]

/-- The absolute round Laplacian bound on the original uncapped heat
density. -/
theorem actual_moving_density_lap_le (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := actualMovingDensity hn p h hε b u q
    |lapS (H t) x| ≤ deriv (fun r => H r x) t + (5/4)*H t x/t :=
  (actual_moving_density_evolution hn p h hs hε hb hM u q hq hu ht htU hx).2

end YauGap.Moving
