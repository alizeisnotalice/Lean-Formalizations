module

public import Gap.Angular.ActualPrimitiveWeakGreen
public import Gap.Angular.WeakPotentialCaccioppoli

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Central potential gradient bound for the actual Bellman weight and moving
scale. The ambient cutoff's gradient vanishes where the cutoff vanishes
on the open high-level set. -/
theorem actual_primitive_central_caccioppoli (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) {s ε b M : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (u q : RoundDomain n) (hq : ∀ᵐ y ∂weighted ρ, |weightedH2Value p q y| ≤ M)
    (hq₀ : weightedH2Value p q ≠ 0)
    (hu : ∀ᵐ y ∂weighted ρ, max
      (obstacleY p h ε u y - weightedH2Value p (intrinsicHeatAverageGraph hn p h (ε^2) q) y)
      (obstacleZ p h s ε u y - obstacleZ p h s ε q y) = 0)
    {t C : ℝ} (ht : 0 < t) (htU : 2*t ≤ ε^2/32) (hC : 0 ≤ C)
    (hCen : C*s ≤ scaleCeiling s t/(2^52 : ℝ)) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let W := obstacleWeight b (weightedH2Value p u)
    (∀ x, C*s < v t x → η x = 0) →
    (∫ x, η x^2*‖D x‖^2 ∂round n) ≤
      (8*C/s)*(∫ x, W x*η x^2 ∂weighted ρ)+408*C^2*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let v := movingScale s (ε^2/32) heatCutoff (actualScaleInput hn p h hε b u q)
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let V x := scalePrimitive v t x/s
  let W := obstacleWeight b (weightedH2Value p u)
  let R x := ρ x*W x/s+(51/t)*(v t x/s)
  let S := {x | v t x ≤ scaleCeiling s t/(2^52 : ℝ)}
  change (∀ x, C*s < v t x → η x = 0) → _
  intro hSupp
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (actual_spatial_moving_scale hn p h hs hε hb hM u q hq hq₀ hu ht
      (by linarith only [ht,htU]) (by simpa only [Metric.mem_sphere,dist_zero_right] using hx)).2.2.1.continuous
  have hSuppS (x : Amb n) (hx : x ∉ S) : η x = 0 := hSupp x (hCen.trans_lt (lt_of_not_ge hx))
  have hHeight : ∀ᵐ x ∂μ, (η x ≠ 0 ∨ gradS η x ≠ 0) → V x ≤ 4*C := by
    filter_upwards [round_support n] with x hx hηx
    have hvC : v t x ≤ C*s := by
      by_contra hnC
      have hGt := lt_of_not_ge hnC
      have he : η =ᶠ[𝓝 x] (fun _ : Amb n ↦ (0:ℝ)) :=
        (hv.continuousAt.eventually (lt_mem_nhds hGt)).mono (fun y hy ↦ hSupp y hy)
      have hg : gradS η x = 0 := by
        unfold gradS gradient
        rw [he.fderiv_eq (𝕜 := ℝ)]
        simp
      exact hηx.elim (fun hNz ↦ hNz (hSupp x hGt)) (fun hNz ↦ hNz hg)
    have hP := (actual_scale_primitive_active hn p h hs hε hb hM u q hq hq₀ hu ht htU hx
      (hvC.trans hCen)).2.2.2
    apply (div_le_iff₀ hs).2
    exact hP.trans (by nlinarith only [hvC])
  have hV := actual_normalized_primitive_HOne hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hPos : ∀ᵐ x ∂μ, 0 ≤ V x := (round_support n).mono fun x hx ↦
    actual_normalized_primitive_nonneg hn p h hs hε hb hM u q hq hq₀ hu htU hx
  obtain ⟨hRI,hRPos,hDist⟩ := actual_normalized_primitive_weak_green hn p h hs hε hb hM u q hq hq₀ hu ht htU
  have hEst := weak_potential_caccioppoli hV hPos hRI hRPos
    (fun _ hδ ↦ actual_normalized_primitive_uniform_jet_approx hn p h hs hε hb hM u q hq hq₀ hu ht htU hδ)
    (fun {_} hψ hz hψS ↦ hDist hψ hz (fun x hx ↦ hψS x (not_le.mpr hx)))
    hη hSuppS (show 0 ≤ 4*C by positivity) hHeight
  let E := ∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂μ
  let J := ∫ x,η x^2*‖D x‖^2 ∂μ
  let G := ∫ x,‖gradS η x‖^2 ∂μ
  let F := ∫ x,t⁻¹*η x^2 ∂μ
  let B := ∫ x,W x*η x^2 ∂weighted ρ
  have hVol := isotropic_round_stress hn
  have hEI : Integrable (fun x ↦ t⁻¹*η x^2) μ := hVol.integrable ((hη.continuous.pow 2).const_mul _)
  have hGI : Integrable (fun x ↦ ‖gradS η x‖^2) μ := hVol.integrable ((contDiff_gradS hη).continuous.norm.pow 2)
  have hE : E = F+G := integral_add hEI hGI
  have hG₀ : 0 ≤ G := integral_nonneg (fun _ ↦ sq_nonneg _)
  obtain ⟨P,hP⟩ := norm_ae_bounded_round (round_support n) (hη.continuous.pow 2).continuousOn
  have hEtaSq := show AEStronglyMeasurable (fun x ↦ η x^2) μ from (hη.continuous.pow 2).aestronglyMeasurable
  have hR_upper : (∫ x,R x*η x^2 ∂μ) ≤ B/s+51*C*F := by
    have huM : ∀ᵐ y ∂weighted ρ, weightedH2Value p u y ≤ M := by
      filter_upwards [obstacle_solution_below hn p h hs.le hε.le hu,hq] with x hx hq
      exact hx.trans ((le_abs_self _).trans hq)
    have hWI := (integrable_densityTimes h (obstacleWeight_integrable p h u b M huM)).div_const s
    have hH := (((hVol.integrable hv).div_const s).const_mul (51/t))
    have hTimes {k : Amb n → ℝ} (hk : Integrable k μ) : Integrable (fun x ↦ k x*η x^2) μ := by
      simpa only [mul_comm (k _) (_^2)] using hk.bdd_mul hEtaSq hP
    have hR_eq : ∀ x, R x*η x^2 = (ρ x*W x/s)*η x^2+((51/t)*(v t x/s))*η x^2 := by
      intro x
      exact add_mul _ _ _
    have hB : (∫ x,(ρ x*W x/s)*η x^2 ∂μ) = B/s := by
      dsimp only [B]
      rw [weighted_integral_eq_mul h,← integral_div]
      exact integral_congr_ae (ae_of_all μ (fun _ ↦ by ring))
    rw [integral_congr_ae (ae_of_all μ hR_eq),integral_add (hTimes hWI) (hTimes hH),hB]
    apply add_le_add_right
    dsimp only [F]
    rw [← integral_const_mul]
    apply integral_mono_ae (hTimes hH) (hEI.const_mul _)
    refine ae_of_all μ fun x ↦ ?_
    by_cases hz : C*s < v t x
    · simp [hSupp x hz]
    · have hx : v t x/s ≤ C := (div_le_iff₀ hs).2 (not_lt.mp hz)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 51/t))
        (sq_nonneg (η x))
      convert hh using 1 <;> ring
  change J ≤ (8*C/s)*B+408*C^2*E
  change J ≤ 2*(4*C)*(∫ x,R x*η x^2 ∂μ)+4*(4*C)^2*G at hEst
  rw [hE]
  have hUp := mul_le_mul_of_nonneg_left hR_upper (by positivity : 0 ≤ 2*(4*C))
  have hGG := mul_nonneg (sq_nonneg C) hG₀
  simp only [div_eq_mul_inv] at hUp ⊢
  nlinarith only [hEst,hUp,hGG]

end YauGap.Geometry
