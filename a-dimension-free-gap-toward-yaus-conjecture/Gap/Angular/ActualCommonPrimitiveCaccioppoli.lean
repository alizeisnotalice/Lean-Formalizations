module

public import Gap.Angular.ActualCommonPrimitiveWeakGreen
public import Gap.Angular.WeakPotentialCaccioppoli

open MeasureTheory Filter Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Limit YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The local volume gradient bound for the true common central primitive,
with the entire positive common source under the weighted integral. -/
theorem actual_common_primitive_central_caccioppoli {hn : 0 < n} {p : RoundDensityBounds ρ}
    {h : SmoothPair ρ A} {s : ℝ} {ι : Type*} (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t C : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) (hC : 0 ≤ C)
    (hCen : C*s ≤ scaleCeiling s t/(2^52 : ℝ)) {η : Amb n → ℝ} (hη : ContDiff ℝ ∞ η) :
    let v := Q.scale
    let D x := s⁻¹ • scalePrimitiveGradient v t x
    let W := Q.weight
    (∀ x, C*s < v t x → η x = 0) →
    (∫ x, η x^2*‖D x‖^2 ∂round n) ≤
      (8*C/s)*(∫ x, W x*η x^2 ∂weighted ρ)+408*C^2*(∫ x,t⁻¹*η x^2+‖gradS η x‖^2 ∂round n) := by
  let μ := round n
  let v := Q.scale
  let D x := s⁻¹ • scalePrimitiveGradient v t x
  let V x := scalePrimitive v t x/s
  let W := Q.weight
  let R x := ρ x*W x/s+(51/t)*(v t x/s)
  let S := {x | v t x ≤ scaleCeiling s t/(2^52 : ℝ)}
  change (∀ x, C*s < v t x → η x = 0) → _
  intro hSupp
  have hv : Continuous (v t) := by
    obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0:Amb n)) (r := Real.sqrt n)).mpr
      (Real.sqrt_nonneg _)
    exact (Q.spatial hs ht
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
    have hP := (actual_common_primitive_bounds Q hs ht htU hx).2.2 (hvC.trans hCen)
    apply (div_le_iff₀ hs).2
    exact hP.trans (by nlinarith only [hvC])
  have hV := actual_common_normalized_primitive_HOne Q hs ht htU
  have hPos : ∀ᵐ x ∂μ, 0 ≤ V x := (round_support n).mono fun x hx ↦
    actual_common_normalized_primitive_nonneg Q hs ht htU hx
  obtain ⟨hRI,hRPos,hDist⟩ := actual_common_normalized_primitive_weak_green Q hs ht htU
  have hEst := weak_potential_caccioppoli hV hPos hRI hRPos
    (fun _ hδ ↦ actual_common_normalized_primitive_uniform_jet_approx Q hs ht htU hδ)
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
    obtain ⟨hW₀,hWm,hWB⟩ := Q.weight_bounded hs.le
    let : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    have hWi : Integrable W (weighted ρ) := Integrable.of_bound hWm _
      (hWB.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (hW₀ x)])
    have hWI := (integrable_densityTimes h hWi).div_const s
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
