module

public import Gap.Angular.ActualPrimitiveHOne
public import Gap.Angular.ActualCommonPrimitiveHOne
public import Gap.Angular.ActualCommonPotentialWeakLaplacian
public import Gap.Angular.CommonPrimitiveComparison
public import Gap.Moving.KernelSpatialTransport

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The actual common primitive is nonnegative on the sphere. -/
theorem actual_common_normalized_primitive_nonneg {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    0 ≤ scalePrimitive Q.scale t x/s := by
  have hh := (actual_common_primitive_bounds Q hs ht htU hx).2.1
  have hv := (Q.temporal hs hx ht htU).1
  exact div_nonneg ((div_nonneg hv.le (by norm_num)).trans hh) hs.le

/-- Normalized weak Green bound on the actual common central potential. -/
theorem actual_common_normalized_primitive_weak_green {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) :
    let v := Q.scale
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let R x := ρ x * Q.weight x/s + (51/t)*(v t x/s)
    Integrable R (round n) ∧ (∀ᵐ x ∂round n, 0 ≤ R x) ∧
      ∀ {ψ : Amb n → ℝ}, ContDiff ℝ ∞ ψ → (∀ᵐ x ∂round n, 0 ≤ ψ x) →
        (∀ x, scaleCeiling s t/(2^52 : ℝ) < v t x → ψ x = 0) →
        (∫ x, ⟪D x,gradS ψ x⟫_ℝ ∂round n) ≤ ∫ x, R x*ψ x ∂round n := by
  let μ := round n
  let v := Q.scale
  let W := Q.weight
  let H x := ρ x*W x
  let R x := H x/s+(51/t)*(v t x/s)
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (Q.spatial hs ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  obtain ⟨hW₀,hWm,hWB⟩ := Q.weight_bounded hs.le
  let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hWi : Integrable W (weighted ρ) := Integrable.of_bound hWm _ (hWB.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
  have hHI : Integrable H μ := integrable_densityTimes h hWi
  have hvI := (memLp_roundSupport (round_support n) hv).integrable (by norm_num : (1:ENNReal) ≤ 2)
  refine ⟨(hHI.div_const _).add ((hvI.div_const _).const_mul _),?_,?_⟩
  · filter_upwards [round_support n] with x hx
    have hρ := (h.2.2.2 x hx).1.le
    have hWx : 0 ≤ W x := hW₀ x
    have hvx := (Q.temporal hs hx ht htU).1.le
    change 0 ≤ R x
    dsimp only [R,H]
    positivity
  · intro ψ hψ hψPos hψS
    have hV := actual_common_normalized_primitive_HOne Q hs ht htU
    have hG := round_green_smooth_HOne hn hV hψ
    have hLap := actual_common_primitive_weak_laplacian_upper_of_support Q hs ht htU hψ hψPos hψS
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
