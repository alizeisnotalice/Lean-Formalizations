module

public import Gap.Endpoint.CommonSpatialScore
public import Gap.Moving.TruncatedPotentialLaplacian

open MeasureTheory Filter Set InnerProductSpace YauGap.Heat YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Exact moving heat evolution and the separate positive correction bound
for a component of the real common source. -/
theorem common_component_potential_evolution (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let H := commonComponentMovingDensity hn p h hε b u q
    let C := commonAuxiliaryCorrectionCoeff ε
    let G := intrinsicAuxiliaryGraph hn p h (pow_pos hε 2) |weightedH2Value p q|
    let R l := auxiliaryQuartic C l p (G l)
    let Rt := auxiliaryQuartic_dot C t p h (G t)
    let HR l := stressHeatApply (weighted ρ) (R l) l x
    HasDerivAt (fun l ↦ H l x) (stressHeatApply (weighted ρ) Rt t x+lapS (H t) x) t ∧
      DifferentiableAt ℝ HR t ∧ 0 ≤ HR t ∧ HR t ≤ H t x ∧
      stressHeatApply (weighted ρ) Rt t x ≤ 2*deriv HR t := by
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
  let HR l := stressHeatApply τ (R l) l x
  have hAux := auxiliary_only_heat_score hn p h hθ hC hM hf hfM ht htU hx
  have hNR : 0 ≤ ∫ y,normalHeatScore A t x y*R t y ∂τ := by
    apply integral_nonneg_of_ae
    filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with y hy hA
    exact mul_nonneg (div_nonneg (complement_pos hn hy hA _) (kernel_positive hn ht hx hy).le)
      (mul_nonneg (mul_nonneg hC (pow_nonneg ht.le _)) (obstacleWeight_nonneg _ _ _))
  have hRH : HR t ≤ H t x := stressHeatApply_mono hn ht hx h.2.2.1.2.1 hR (hW.add hR)
    (ae_of_all _ fun y ↦ le_add_of_nonneg_left (obstacleWeight_nonneg _ _ _))
  obtain ⟨hRD,hRP,hRS,_⟩ := hAux
  change (∫ y,normalHeatScore A t x y*R t y ∂τ)+(1/2)*stressHeatApply τ Rt t x+(3/2)*HR t/t ≤ deriv HR t at hRS
  have hRP' : 0 ≤ HR t := hRP
  have hP := div_nonneg hRP' ht.le
  refine ⟨hHd,hRD.differentiableAt,hRP',hRH,?_⟩
  change stressHeatApply τ Rt t x ≤ 2*deriv HR t
  rw [show (3/2)*HR t/t = (3/2)*(HR t/t) by ring] at hRS
  linarith only [hRS,hP,hNR]

end YauGap.Geometry
