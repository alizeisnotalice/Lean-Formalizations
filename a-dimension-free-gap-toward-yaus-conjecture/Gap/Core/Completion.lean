module

public import Gap.Core.Quadratic
public import Mathlib.Topology.MetricSpace.Cauchy

/-! # Passage to the common mass-and-energy completion -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology

namespace YauGap

theorem quadratic_limit_of_cauchy {q : ℕ → ℝ} (h0 : ∀ i, 0 ≤ q i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (Real.sqrt (q i) - Real.sqrt (q j)) ^ 2 < ε) :
    ∃ a : ℝ, Tendsto q atTop (𝓝 a) := by
  have hc : CauchySeq (fun i => Real.sqrt (q i)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := h (ε ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [sq_abs]; exact hN i hi j hj
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a ^ 2, by simpa only [Real.sq_sqrt (h0 _)] using ha.pow 2⟩

variable {n : ℕ} {τ : Measure (Amb n)} {A : Amb n → End n} {v w : ℕ → Amb n → ℝ}

theorem TestCauchy.variance_limit (hv : TestCauchy τ A v) (h : IsStress τ A) :
    ∃ V : ℝ, Tendsto (fun i => variance τ (v i)) atTop (𝓝 V) := by
  apply quadratic_limit_of_cauchy (fun i => variance_nonneg τ (v i))
  intro ε hε
  obtain ⟨N,hN⟩ := hv.2 ε hε
  refine ⟨N, fun i hi j hj => ?_⟩
  have hh : Continuous (v i - v j) := (hv.1 i).continuous.sub (hv.1 j).continuous
  exact (h.variance_sqrt_sub_sq (hv.1 i).continuous (hv.1 j).continuous).trans_lt
    ((h.variance_le hh).trans_lt
      ((le_add_of_nonneg_right (h.energy_nonneg _)).trans_lt (hN i hi j hj)))

theorem TestCauchy.energy_limit (hv : TestCauchy τ A v) (h : IsStress τ A) :
    ∃ Q : ℝ, Tendsto (fun i => energy τ A (v i)) atTop (𝓝 Q) := by
  apply quadratic_limit_of_cauchy (fun i => h.energy_nonneg (v i))
  intro ε hε
  obtain ⟨N,hN⟩ := hv.2 ε hε
  refine ⟨N, fun i hi j hj => ?_⟩
  exact (h.energy_sqrt_sub_sq (hv.1 i) (hv.1 j)).trans_lt
    ((le_add_of_nonneg_left (massSq_nonneg _ _)).trans_lt (hN i hi j hj))

/-- No smoothness, density lower bound or ellipticity of the stress is added. -/
theorem extend_smooth_bound (c : ℝ) (hc : SmoothBound c) : CompletedBound c := by
  intro n hn τ A h v hv
  obtain ⟨V,hV⟩ := hv.variance_limit h
  obtain ⟨Q,hQ⟩ := hv.energy_limit h
  exact ⟨V, Q, hV, hQ, le_of_tendsto_of_tendsto' (hV.const_mul _) hQ
    (fun i => hc n hn τ A h (v i) (hv.1 i))⟩

end YauGap
