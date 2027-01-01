module

public import Gap.Moving.IntrinsicHeatX

@[expose] public noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped InnerProductSpace NNReal Topology

namespace YauGap.Moving

open YauGap.Selection.Compact YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem intrinsicHeatFlow_continuous_time (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (f : Lp ℝ 2 (weighted ρ)) :
    Continuous (fun t : ℝ≥0 => intrinsicHeatFlow hn p h t f) := by
  rw [continuous_iff_continuousAt]
  intro t
  let b := (intrinsicCompact hn p h).spectralBasis
  refine tendsto_of_dominated_hilbert_coordinates b (𝓝 t) _ _ f 2 ?_ ?_
  · intro i
    simp only [b, intrinsicHeatFlow_repr]
    exact ((Real.continuous_exp.comp (NNReal.continuous_coe.mul continuous_const).neg).mul continuous_const).continuousAt
  · apply Eventually.of_forall
    intro r i
    let k := i.1⁻¹ - 1
    have hk := intrinsicFrequency_nonneg hn p h i
    have hbound (a : ℝ≥0) : Real.exp (-((a : ℝ) * k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg a.coe_nonneg hk))
    rw [map_sub]
    change |b.repr (intrinsicHeatFlow hn p h r f) i - b.repr (intrinsicHeatFlow hn p h t f) i| ≤ _
    rw [intrinsicHeatFlow_repr, intrinsicHeatFlow_repr, ← sub_mul, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      convert add_le_add (hbound r) (hbound t) using 1 <;> norm_num)

/-- The genuine intrinsic heat acts continuously in time on its H² graph,
including time zero. -/
def intrinsicGraphEvolution (hn : 0 < n) (p : RoundDensityBounds ρ) (h : SmoothPair ρ A)
    (t : ℝ≥0) (q : RoundDomain n) : RoundDomain n :=
  (intrinsicShift hn p h).symm (intrinsicHeatFlow hn p h t (intrinsicShift hn p h q))

theorem intrinsicGraphEvolution_zero (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (q : RoundDomain n) : intrinsicGraphEvolution hn p h 0 q = q := by
  rw [intrinsicGraphEvolution, intrinsicHeatFlow_zero, ContinuousLinearEquiv.symm_apply_apply]

theorem intrinsicGraphEvolution_eq (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (q : RoundDomain n) :
    intrinsicGraphEvolution hn p h t q = intrinsicHeatGraph hn p h t ht (weightedH2Value p q) := by
  rw [intrinsicGraphEvolution, ← intrinsicShift_heat_comm hn p h t ht q,
    ContinuousLinearEquiv.symm_apply_apply]

theorem intrinsicGraphEvolution_continuous (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (q : RoundDomain n) :
    Continuous (fun t => intrinsicGraphEvolution hn p h t q) :=
  (intrinsicShift hn p h).symm.continuous.comp
    (intrinsicHeatFlow_continuous_time hn p h (intrinsicShift hn p h q))

theorem value_intrinsicGraphEvolution (hn : 0 < n) (p : RoundDensityBounds ρ)
    (h : SmoothPair ρ A) (t : ℝ≥0) (q : RoundDomain n) :
    weightedH2Value p (intrinsicGraphEvolution hn p h t q) =
      intrinsicHeatFlow hn p h t (weightedH2Value p q) := by
  by_cases ht : t = 0
  · simp only [ht, intrinsicGraphEvolution_zero, intrinsicHeatFlow_zero]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
  rw [intrinsicGraphEvolution_eq hn p h t ht' q, value_intrinsicHeatGraph]

end YauGap.Moving
