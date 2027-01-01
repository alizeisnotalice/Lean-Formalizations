module

public import Gap.Endpoint.CommonScaleVolumeDensity

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery
open scoped ContDiff ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The mass of the common positive law is paid by the same constituent
source squares that pay for the evolving auxiliary correction. -/
theorem CommonPhysicalSources.law_mass_sq_budget (Q : CommonPhysicalSources hn p h s ι) (hs : 0 ≤ s) :
    Q.law univ ≤ ENNReal.ofReal (∑ i ∈ Q.indices,
      Q.c i*((Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)) := by
  let τ := weighted ρ
  let V := weightedH2Value p
  let _ : IsProbabilityMeasure τ := h.2.2.1.1
  have hW (i : ι) (hi : i ∈ Q.indices) :
      Integrable (Q.component i).weight τ ∧
      ∫ y, (Q.component i).weight y ∂τ ≤ (Q.component i).M^2*‖V (Q.component i).q‖^2 := by
    let O := Q.component i
    let g := V O.q
    let z := V O.u
    have hZi := commonObstacle_weight_bounds O hs
    have hiW := obstacleWeight_integrable p h O.u O.b O.M hZi
    have hgSq : Integrable (fun y => (g y)^2) τ := (L2.integrable_inner (𝕜 := ℝ) g g).congr
      (Eventually.of_forall fun y => (pow_two (g y)).symm)
    have hNorm : (∫ y, (g y)^2 ∂τ) = ‖g‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      simp only [Real.inner_apply,pow_two]
      rfl
    refine ⟨hiW,?_⟩
    rw [← hNorm,← integral_const_mul]
    apply integral_mono_ae hiW (hgSq.const_mul (O.M^2))
    filter_upwards [O.source_bound,obstacle_solution_below hn p h hs O.ε_pos.le O.obstacle_eq]
      with y hBound hy
    change |g y| ≤ O.M at hBound
    change z y ≤ g y at hy
    let Z := max (z y-O.b) 0
    have hZ : 0 ≤ Z := le_max_right _ _
    have hg : Z ≤ |g y| := max_le ((sub_le_self _ O.b_nonneg).trans (hy.trans (le_abs_self _))) (abs_nonneg _)
    have hu := mul_le_mul (pow_le_pow_left₀ hZ (hg.trans hBound) 2)
      (pow_le_pow_left₀ hZ hg 2) (sq_nonneg Z) (sq_nonneg O.M)
    rw [sq_abs] at hu
    change Z^4 ≤ O.M^2*(g y)^2
    exact (show Z^4 = Z^2*Z^2 by ring).le.trans hu
  have hW' := Q.weight_bounded hs
  have hWi : Integrable Q.weight τ := by
    unfold CommonPhysicalSources.weight commonWeight
    apply integrable_finsetSum
    exact fun i hi => (hW i hi).1.const_mul _
  rw [CommonPhysicalSources.law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hWi (Eventually.of_forall hW'.1)]
  apply ENNReal.ofReal_le_ofReal
  change (∫ y, ∑ i ∈ Q.indices, Q.c i*(Q.component i).weight y ∂τ) ≤ _
  rw [integral_finsetSum _ (fun i hi => (hW i hi).1.const_mul _)]
  simp_rw [integral_const_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hW i hi).2 (Q.positive i hi).le

end YauGap.Endpoint
