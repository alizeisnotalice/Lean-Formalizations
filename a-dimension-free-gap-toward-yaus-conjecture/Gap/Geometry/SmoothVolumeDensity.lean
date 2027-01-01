module

public import Gap.Moving.SobolevGraph
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Smooth ambient tests are dense in the physical round volume space -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric YauGap.Moving
open scoped ContDiff Topology ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def smoothVolumeL2 (f : {f : Amb n → E // ContDiff ℝ ∞ f}) : Lp E 2 (round n) :=
  (memLp_roundSupport (round_support n) f.property.continuous).toLp f.val

theorem smoothVolumeL2_ae (f : {f : Amb n → E // ContDiff ℝ ∞ f}) :
    smoothVolumeL2 f =ᵐ[round n] f.val := MemLp.coeFn_toLp _

set_option maxHeartbeats 1300000 in
theorem boundedContinuous_mem_closure_smoothVolumeL2 (f : BoundedContinuousFunction (Amb n) E) :
    BoundedContinuousFunction.toLp 2 (round n) ℝ f ∈ closure (range (smoothVolumeL2 (n := n) (E := E))) := by
  apply Metric.mem_closure_iff.2
  intro δ hδ
  let S := sphere (0 : Amb n) (Real.sqrt (n:ℝ))
  have hS : IsCompact S := isCompact_sphere _ _
  have hf : UniformContinuousOn f (cthickening 1 S) :=
    hS.cthickening.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨r,hr,hf₀⟩ := Metric.uniformContinuousOn_iff.mp hf (δ/2) (half_pos hδ)
  obtain ⟨g,hg,hg₀⟩ := f.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos hr)
  have hNear (x : Amb n) (hx : x ∈ S) : ‖g x-f x‖ ≤ δ/2 := by
    rw [← dist_eq_norm]
    apply hg₀ x (δ/2)
    intro y hy
    rw [mem_ball,lt_min_iff] at hy
    exact (hf₀ _ (mem_cthickening_of_dist_le _ x _ _ hx hy.1.le)
      _ (self_subset_cthickening _ hx) hy.2).le
  let G := smoothVolumeL2 (n := n) (E := E) ⟨g,hg⟩
  let F := BoundedContinuousFunction.toLp 2 (round n) ℝ f
  refine ⟨G,mem_range_self _,?_⟩
  have hA : ∀ᵐ x ∂round n, ‖(G-F) x‖ ≤ δ/2 := by
    filter_upwards [round_support n,Lp.coeFn_sub G F,smoothVolumeL2_ae ⟨g,hg⟩,
      BoundedContinuousFunction.coeFn_toLp 2 (round n) ℝ f] with x hx hDiff hg' hf'
    have hxS : x ∈ S := mem_sphere_zero_iff_norm.mpr hx
    rw [hDiff,Pi.sub_apply,show G x = g x from hg',show F x=f x from hf']
    exact hNear x hxS
  rw [dist_comm,dist_eq_norm]
  have hh := Lp.norm_le_of_ae_bound (half_pos hδ).le hA
  refine lt_of_le_of_lt ?_ (half_lt_self hδ)
  have h₁ : measureUnivNNReal (round n) = 1 := by simp [measureUnivNNReal]
  simpa only [h₁,NNReal.coe_one,Real.one_rpow,one_mul] using hh

theorem smoothVolumeL2_denseRange :
    DenseRange (smoothVolumeL2 (n := n) (E := E)) := by
  intro u
  have hD := BoundedContinuousFunction.toLp_denseRange E (round n) ℝ (p := (2:ℝ≥0∞)) (by norm_num)
  exact closure_minimal (range_subset_iff.2 boundedContinuous_mem_closure_smoothVolumeL2) isClosed_closure (hD u)

end YauGap.Geometry
