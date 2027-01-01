module

public import Gap.Angular.ActualPrimitiveHOne
public import Gap.Moving.KernelSpatialTransport

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The true normalized primitive is nonnegative on the sphere. -/
theorem actual_normalized_primitive_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (htU : 2*t ≤ ε^2/32) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    0 ≤ scalePrimitive v t x/s := by
  dsimp only [scalePrimitive]
  refine div_nonneg (setIntegral_nonneg measurableSet_Ioo (fun l hl ↦ ?_)) hs.le
  have hlU : 2*l ≤ ε^2/32 := by linarith only [htU,hl.2]
  exact div_nonneg (actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu hl.1 hlU hx).1.le hl.1.le

/-- Green form of the central distributional inequality, after division by
its original charge scale. The potential and its weak gradient are the
actual physical moving primitives. -/
theorem actual_normalized_primitive_weak_green (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let R x := ρ x * obstacleWeight b (weightedH2Value p u) x/s + (51/t)*(v t x/s)
    Integrable R (round n) ∧ (∀ᵐ x ∂round n, 0 ≤ R x) ∧
      ∀ {ψ : Amb n → ℝ}, ContDiff ℝ ∞ ψ → (∀ᵐ x ∂round n, 0 ≤ ψ x) →
        (∀ x, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0) →
        (∫ x, ⟪D x,gradS ψ x⟫_ℝ ∂round n) ≤ ∫ x, R x*ψ x ∂round n := by
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let W := obstacleWeight b (weightedH2Value p u)
  let H x := ρ x*W x
  let R x := H x/s+(51/t)*(v t x/s)
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have huM : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M := by
    filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hq
    exact hx.trans ((le_abs_self _).trans hq)
  have hHI : Integrable H μ := integrable_densityTimes h (obstacleWeight_integrable p h u b M huM)
  have hvI := (memLp_roundSupport (round_support n) hv).integrable (by norm_num : (1:ENNReal) ≤ 2)
  refine ⟨(hHI.div_const _).add ((hvI.div_const _).const_mul _),?_,?_⟩
  · filter_upwards [round_support n] with x hx
    have hρ := (h.2.2.2 x hx).1.le
    have hWx : 0 ≤ W x := by change 0 ≤ posPow 4 _; exact pow_nonneg (le_max_right _ _) _
    have hvx := (actual_temporal_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht htU hx).1.le
    change 0 ≤ R x
    dsimp only [R,H]
    positivity
  · intro ψ hψ hψPos hψS
    have hV := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
    have hG := round_green_smooth_HOne hn hV hψ
    have hLap := actual_primitive_weak_laplacian_upper_of_support hn p h hs hε hb hM
      u q hq hq₀ hu ht htU hψ hψPos hψS
    rw [weighted_integral_eq_mul h] at hLap
    obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hψ.continuous.continuousOn
    have hTimes {k : Amb n → ℝ} (hk : Integrable k μ) : Integrable (fun x ↦ k x*ψ x) μ := by
      simpa only [mul_comm (k _) (ψ _)] using hk.bdd_mul hψ.continuous.aestronglyMeasurable hC
    have hInt : (∫ x,R x*ψ x ∂μ) =
        ((∫ x,ρ x*(ψ x*W x) ∂μ) + (51/t)*(∫ x,v t x*ψ x ∂μ))/s := by
      have hPt (x : Amb n) : R x*ψ x = (H x*ψ x)/s+((51/t)*(v t x*ψ x))/s := by
        dsimp only [R]
        ring
      simp only [hPt,integral_add ((hTimes hHI).div_const _) (((hTimes hvI).const_mul _).div_const _),
        integral_div,integral_const_mul]
      have hHe : (∫ x,H x*ψ x ∂μ) = ∫ x,ρ x*(ψ x*W x) ∂μ :=
        integral_congr_ae (ae_of_all μ fun x ↦ by dsimp only [H]; ring)
      rw [hHe]
      ring
    change (∫ x,⟪s⁻¹ • scalePrimitiveGradient v t x,gradS ψ x⟫_ℝ ∂μ) ≤ ∫ x,R x*ψ x ∂μ
    rw [hInt,← hG]
    have hLeft : (∫ x, (scalePrimitive v t x/s)*(-lapS ψ x) ∂μ) =
        (∫ x, scalePrimitive v t x*(-lapS ψ x) ∂μ)/s := by
      rw [← integral_div]
      exact integral_congr_ae (ae_of_all μ fun x ↦ by ring)
    rw [hLeft]
    exact div_le_div_of_nonneg_right hLap hs.le

end YauGap.Geometry
