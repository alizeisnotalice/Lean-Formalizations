module

public import Gap.Moving.MovingHeatJets
public import Gap.Moving.ActualSaturation

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Moving

open YauGap.Heat YauGap.Recovery YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem actual_moving_heat_jets (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 ≤ s) (hε : 0 < ε) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) :
    let H := actualMovingDensity hn p h hε b u q
    let D := (univ : Set (Amb n)) ×ˢ Icc t (ε^2/32)
    ContinuousOn (fun z : Amb n × ℝ => H z.2 z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (H z.2) z.1) D ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ (gradS (H z.2)) z.1) D := by
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  let θ := ε^2
  have hθ : 0 < θ := pow_pos hε _
  let τ := weighted ρ
  let f := |weightedH2Value p q|
  let W := obstacleWeight b (weightedH2Value p u)
  let R := fun l => auxiliaryQuartic (auxiliaryCorrectionCoeff ε) l p
    (intrinsicAuxiliaryGraph hn p h hθ f l)
  have hfM : ∀ᵐ y ∂τ, f y ≤ M := by
    filter_upwards [Lp.coeFn_abs (weightedH2Value p q),hq] with y hy hqy
    exact hy.trans_le hqy
  have huM : ∀ᵐ y ∂τ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs hε.le hu,hq] with y huy hqy
    exact huy.trans ((le_abs_self _).trans hqy)
  let hWi := obstacleWeight_memLp p h u b M huM
  let fW := hWi.toLp W
  let aux := auxiliaryQuarticLp hn p h hθ (abs_nonneg (weightedH2Value p q)) hfM
    (auxiliaryCorrectionCoeff ε)
  let F := fun l => fW+aux l
  have hFc : ContinuousOn F (Icc t (ε^2/32)) := by
    intro l hl
    have hpos : 0 < l := ht.trans_le hl.1
    have hθl : 0 < θ-2*l := by dsimp [θ]; linarith only [hl.2,hpos]
    obtain ⟨d,hd,_⟩ := auxiliaryQuarticLp_hasDerivAt hn p h hθ hM
      (abs_nonneg (weightedH2Value p q)) hfM (auxiliaryCorrectionCoeff ε) hpos hθl
    exact (hd.const_add fW).continuousAt.continuousWithinAt
  have hEq : (fun l x => stressHeatApply τ (F l) l x) = actualMovingDensity hn p h hε b u q := by
    funext l x
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add fW (aux l),hWi.coeFn_toLp,
      auxiliaryQuarticLp_ae hn p h hθ (abs_nonneg (weightedH2Value p q)) hfM
        (auxiliaryCorrectionCoeff ε) l] with y hy hw hr
    change kernel n l x y * (F l) y = kernel n l x y * (W y+R l y)
    rw [show F l y = fW y + aux l y from hy,show fW y = W y from hw,
      show aux l y = R l y from hr]
  have hJ := moving_heat_spatial_jets hn h ht hFc
  dsimp only at hJ ⊢
  change ContinuousOn (fun z : Amb n × ℝ => (fun l x => stressHeatApply τ (F l) l x) z.2 z.1) _ ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ ((fun l x => stressHeatApply τ (F l) l x) z.2) z.1) _ ∧
    ContinuousOn (fun z : Amb n × ℝ => fderiv ℝ
      (gradS ((fun l x => stressHeatApply τ (F l) l x) z.2)) z.1) _ at hJ
  rwa [hEq] at hJ

end YauGap.Moving
