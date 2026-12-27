module

public import R543.ActualANCGrid

@[expose] public section

/-! Geometric contraction of *actual physical measure* on a shared list of
singular scales. The larger comparison ball is the parent's mass budget. -/
namespace R543.Actual

open MeasureTheory Set Metric R339.Actual R339.CSWZ
open scoped ENNReal NNReal BigOperators Pointwise Classical
noncomputable section
set_option maxHeartbeats 5000000

def coarseSet {d : ℕ} (Q : Finset (Param d)) (H i : ℕ) : Finset (Param d) :=
  Q.image (snap (dyScale (i+H)))

def coarseMass {d : ℕ} (μ : Measure (Param d)) (K H : ℕ)
    (Q : Finset (Param d)) (i : ℕ) : ℝ≥0∞ :=
  ∑ p ∈ coarseSet Q H i, μ (ball p ((K:ℝ)*dyScale (i+H)))

theorem coarseMass_le {d : ℕ} (μ : Measure (Param d)) [IsProbabilityMeasure μ]
    (K H : ℕ) (Q : Finset (Param d)) (i : ℕ) :
    coarseMass μ K H Q i ≤ (((2*K+3)^d:ℕ):ℝ≥0∞) := by
  have h := gridBall_measure_overlap μ (dyScale_pos (i+H)) (coarseSet Q H i)
    (snap_grid _ _) K univ MeasurableSet.univ
  simpa [coarseMass] using h

theorem gridCarrier_le_coarseMass {d : ℕ} (μ : Measure (Param d))
    (K H j i : ℕ) (hK : 3 ≤ K) (hij : i+H ≤ j)
    (Q : Finset (Param d)) (hQ : GridPoints (dyScale j) Q) :
    μ (gridCarrier j Q) ≤ coarseMass μ K H Q i := by
  have hSub : gridCarrier j Q ⊆ ⋃ p ∈ coarseSet Q H i, ball p ((K:ℝ)*dyScale (i+H)) := by
    intro x hx
    obtain ⟨q,hq,hxq⟩ := gridCarrier_point hQ hx
    apply Set.mem_iUnion₂.mpr
    refine ⟨snap (dyScale (i+H)) q, Finset.mem_image_of_mem _ hq, ?_⟩
    have h1 := snap_dist (dyScale_pos (i+H)) q
    have h2 := dyScale_le _ _ hij
    have h3 : (3:ℝ) ≤ K := by exact_mod_cast hK
    exact (dist_triangle x q _).trans_lt (by nlinarith [dyScale_pos (i+H)])
  exact (measure_mono hSub).trans (measure_biUnion_finset_le _ _)

theorem dyScale_add' (i H : ℕ) : dyScale (i+H) = dyScale i * dyScale H := by
  simp [dyScale,pow_add]

theorem coarseChild_fiber_maps {d : ℕ} (Q : Finset (Param d)) (H i j : ℕ) (hij : i≤j) :
    ∀ q∈coarseSet Q H j, snap (dyScale (i+H)) q∈coarseSet Q H i := by
  intro q hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  rw [snap_nested (Nat.add_le_add_right hij H)]
  exact Finset.mem_image_of_mem _ hx

/-- A transition between two fixed separated shared singular scales.
The same parent mass appears on the right with radius Kρ. -/
theorem actual_common_step {d : ℕ} (μ : Measure (Param d))
    {c r0 : ℝ} (φ : ℝ → ℝ) (hANC : wideGridANC μ c r0 φ)
    (K H i j : ℕ) (hK : (3:ℝ)*c ≤ K) (hij : i < j)
    (β : ℝ) (hβ : 0 < β) (ht : β / dyScale H < 1)
    (hH : 2*dyScale H < 1/((d:ℝ)+1))
    (hr0 : 3*dyScale (i+H) ≤ r0)
    (hsep : ((K:ℝ)+1)*dyScale (j+H) ≤ dyScale (i+H))
    (hthin : ((K:ℝ)+1)*dyScale (j+H) ≤ β*dyScale i)
    (Q : Finset (Param d))
    (hSing : ∀ x∈Q, actualSingular (Q : Set (Param d)) x (dyScale i) β) :
    coarseMass μ K H Q j ≤
      ((((2*K+3)^d:ℕ):ℝ≥0∞) * ENNReal.ofReal (φ (β/dyScale H))) *
        coarseMass μ K H Q i := by
  let ρ := dyScale (i+H)
  let ρ' := dyScale (j+H)
  let N : ℝ≥0∞ := (((2*K+3)^d:ℕ):ℝ≥0∞)
  let θ := ENNReal.ofReal (φ (β/dyScale H))
  let P := coarseSet Q H i
  let T := coarseSet Q H j
  let W (q : Param d) := μ (ball q ((K:ℝ)*ρ'))
  have hρ : 0 < ρ := dyScale_pos _
  have hρ' : 0 < ρ' := dyScale_pos _
  have hmap : ∀ q∈T, snap ρ q∈P := coarseChild_fiber_maps Q H i j hij.le
  have hParent : ∀ p∈P, ∑ q ∈ T.filter (fun q=>snap ρ q=p), W q ≤
      (N*θ) * μ (ball p ((K:ℝ)*ρ)) := by
    intro p hp
    obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hp
    have hxp' : dist x p ≤ ρ := by rw [← hxp]; exact snap_dist hρ x
    obtain ⟨v,a,hv,hSlab⟩ := hSing x hx
    let S := ball p (3*ρ) ∩ gridSlab v a (3*β*dyScale i)
    let A := T.filter (fun q=>snap ρ q=p)
    have hSub : ∀ q∈A, ball q ((K:ℝ)*ρ') ⊆ S := by
      intro q hq y hy
      obtain ⟨hqT,hqp⟩ := Finset.mem_filter.mp hq
      obtain ⟨z,hz,hzq⟩ := Finset.mem_image.mp hqT
      have hzp : snap ρ z=p := by
        rw [← hqp,← hzq]
        exact (snap_nested (Nat.add_le_add_right hij.le H) z).symm
      have hzp' : dist z p ≤ ρ := by rw [← hzp]; exact snap_dist hρ z
      have hzq' : dist z q ≤ ρ' := by rw [← hzq]; exact snap_dist hρ' z
      have hzx : dist z x ≤ 2*ρ := (dist_triangle z p x).trans (by
        rw [dist_comm p x]; linarith)
      have hsmall : dist z x < dyScale i/((d:ℝ)+1) := by
        refine hzx.trans_lt ?_
        dsimp [ρ]
        rw [dyScale_add',mul_comm (dyScale i) (dyScale H),←mul_assoc]
        exact (mul_lt_mul_of_pos_right hH (dyScale_pos i)).trans_eq (by ring)
      have hzSlab := hSlab z hz hsmall
      have hyq : dist y q < (K:ℝ)*ρ' := hy
      have hyz : dist y z < ((K:ℝ)+1)*ρ' := (dist_triangle y q z).trans_lt (by
        rw [dist_comm q z]; linarith)
      refine ⟨?_,?_⟩
      · exact (dist_triangle y z p).trans_lt (by linarith)
      · have hL : |scalarDot v y-a| ≤ |scalarDot v y-scalarDot v z|+|scalarDot v z-a| := by
          convert abs_add_le (scalarDot v y-scalarDot v z) (scalarDot v z-a) using 1 <;> ring
        have hd := dot_le_dist v y z hv
        exact hL.trans_lt (by nlinarith [mul_pos hβ (dyScale_pos i)])
    have hρ0 : 0 < 3*ρ := by positivity
    have ht0 : 0 < β/dyScale H := div_pos hβ (dyScale_pos H)
    have hw : (β/dyScale H)*(3*ρ)=3*β*dyScale i := by
      dsimp [ρ];rw [dyScale_add'];field_simp [ne_of_gt (dyScale_pos H)] <;> ring
    have hSlabBound : μ S ≤ θ * μ (ball p ((K:ℝ)*ρ)) := by
      unfold S
      rw [← hw]
      refine (hANC p (3*ρ) hρ0 hr0 (β/dyScale H) ht0 ht v hv a).trans ?_
      have hB : ball p (c*(3*ρ)) ⊆ ball p ((K:ℝ)*ρ) :=
        ball_subset_ball (by nlinarith)
      exact mul_le_mul_right (measure_mono hB) θ
    have hGrid : GridPoints ρ' A := gridPoint_subset (snap_grid _ _) (Finset.filter_subset _ _)
    calc
      _ = ∑ q ∈ A, μ (ball q ((K:ℝ)*ρ') ∩ S) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [inter_eq_left.mpr (hSub q hq)]
      _ ≤ N * μ S := gridBall_measure_overlap μ hρ' A hGrid K S
        (measurableSet_ball.inter (gridSlab_measurable _ _ _))
      _ ≤ N * (θ * μ (ball p ((K:ℝ)*ρ))) := mul_le_mul_right hSlabBound N
      _ = _ := by rw [mul_assoc]
  change ∑ q ∈ T, W q ≤ (N*θ) * (∑ p ∈ P, μ (ball p ((K:ℝ)*ρ)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap W, Finset.mul_sum]
  exact Finset.sum_le_sum hParent

end
end R543.Actual
