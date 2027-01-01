module

public import Gap.Angular.CommonComponentWeakInitial
public import Gap.Endpoint.CommonSpatialJets

open MeasureTheory Filter Set InnerProductSpace YauGap.Heat YauGap.Recovery
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Uniform bound for the heat density of one fixed common physical sum as
its positive time tends to zero. -/
theorem common_density_uniform_bound (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s) :
    ∃ B ≥ 0, ∀ l ∈ Ioc 0 Q.U, ∀ x, ‖x‖ = Real.sqrt n → |Q.density l x| ≤ B := by
  classical
  have hB (i : ι) (hi : i ∈ Q.indices) : ∃ B ≥ 0, ∀ r ∈ Ioc 0 Q.U, ∀ x, ‖x‖ = Real.sqrt n →
      (Q.component i).density r x ≤ B := by
    let O := Q.component i
    obtain ⟨B,hB,hBd⟩ := common_component_density_bounded hn p h hs O.ε_pos O.b_nonneg O.M_nonneg
      O.u O.q O.source_bound O.obstacle_eq
    exact ⟨B,hB,fun r hr x hx ↦ hBd r ⟨hr.1,hr.2.trans (Q.within_times i hi)⟩ x hx⟩
  choose B hB₀ hB₁ using hB
  let B' i := if hi : i ∈ Q.indices then B i hi else 0
  let Btotal := ∑ i ∈ Q.indices,Q.c i*B' i
  have hBtotal : 0 ≤ Btotal := Finset.sum_nonneg (fun i hi ↦ mul_nonneg (Q.positive i hi).le
    (by simpa only [B',dite_eq_left hi] using hB₀ i hi))
  refine ⟨Btotal,hBtotal,fun r hr x hx ↦ ?_⟩
  rw [abs_of_nonneg ((Q.density_measurable_bounded hs hx).2.1 r hr.1),CommonPhysicalSources.density,ite_eq_left hr]
  exact Finset.sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left
    (by simpa only [B',dite_eq_left hi] using hB₁ i hi r hr x hx) (Q.positive i hi).le)

/-- The real common moving heat has precisely the original common weak
positive measure as its initial trace. -/
theorem common_density_weak_initial (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {ψ : Amb n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Tendsto (fun l ↦ ∫ x,Q.density l x*ψ x ∂round n) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x,ψ x*Q.weight x ∂weighted ρ)) := by
  let τ := weighted ρ
  let μ := round n
  let W i := (Q.component i).weight
  let F i r := Q.c i*(∫ x,(Q.component i).density r x*ψ x ∂μ)
  let K i := Q.c i*(∫ x,ψ x*W i x ∂τ)
  have hF (i : ι) (_ : i ∈ Q.indices) : Tendsto (F i) (𝓝[>] (0:ℝ)) (𝓝 (K i)) :=
    let O := Q.component i
    (common_component_moving_density_weak_initial hn p h hs O.ε_pos O.M_nonneg O.u O.q
      O.source_bound O.obstacle_eq hψ).const_mul (Q.c i)
  have hSum := tendsto_finsetSum Q.indices hF
  have hWi (i : ι) : Integrable (fun x ↦ ψ x*W i x) τ := by
    let O := Q.component i
    obtain ⟨B,hB⟩ := norm_ae_bounded_round h.2.2.1.2.1 hψ.continuous.continuousOn
    exact (obstacleWeight_integrable p h O.u O.b O.M (commonObstacle_weight_bounds O hs.le)).bdd_mul
      hψ.continuous.aestronglyMeasurable hB
  have hWE : (∑ i ∈ Q.indices,K i) = ∫ x,ψ x*Q.weight x ∂τ := by
    simp only [K,← integral_const_mul,← integral_finsetSum Q.indices (fun i _ ↦ (hWi i).const_mul _)]
    apply integral_congr_ae
    exact ae_of_all τ fun x ↦ by
      change (∑ i ∈ Q.indices,Q.c i*(ψ x*W i x)) = ψ x*(∑ i ∈ Q.indices,Q.c i*W i x)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hWE] at hSum
  apply hSum.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),nhdsWithin_le_nhds (Iio_mem_nhds Q.U_pos)] with l hl hU
  have hK (i : ι) : Integrable (fun x ↦ (Q.component i).density l x*ψ x) μ := by
    let O := Q.component i
    have he : O.density l = fun x ↦ stressHeatApply τ (O.heatSource hs.le l) l x := by
      funext x
      apply integral_congr_ae
      filter_upwards [O.heatSource_ae hs.le l] with z hz
      change kernel n l x z * ((O.weight+auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) l p (O.auxiliary l)) z) = _
      rw [hz]
    have : IsProbabilityMeasure τ := h.2.2.1.1
    rw [he]
    exact (isotropic_round_stress hn).integrable ((stressHeatApply_smooth hn h hl
      ((Lp.memLp (O.heatSource hs.le l)).integrable (by norm_num))).continuous.mul hψ.continuous)
  change (∑ i ∈ Q.indices,F i l) = ∫ x,Q.density l x*ψ x ∂μ
  simp only [F,← integral_const_mul,← integral_finsetSum Q.indices (fun i _ ↦ (hK i).const_mul _)]
  apply integral_congr_ae
  exact ae_of_all μ fun x ↦ by
    change (∑ i ∈ Q.indices,Q.c i*((Q.component i).density l x*ψ x)) = Q.density l x*ψ x
    rw [CommonPhysicalSources.density,ite_eq_left (show l ∈ Ioc 0 Q.U from ⟨hl,hU.le⟩),Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)

end YauGap.Geometry
