module

public import Gap.Endpoint.BoundedRoundGraphAlgebra
public import Gap.Endpoint.ExteriorTimeIntegral

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Mixed
open scoped ContDiff ENNReal Topology InnerProductSpace

variable {n : ℕ}

private theorem wedgeComponents_scale_left (a : ℝ) (x y : Amb n) :
    wedgeComponents (a • x) y = a • wedgeComponents x y := by
  unfold wedgeComponents
  rw [← map_smul,map_smul]
  congr 1
  ext1 z
  change (a*⟪x,z⟫_ℝ) • y = a • (⟪x,z⟫_ℝ • y)
  rw [smul_smul]

/-- A product coefficient with two bounded physical graph factors
multiplying a graph gradient has precisely the two differentiated
coefficient terms in its closed exterior derivative. -/
theorem bounded_round_graph_two_factor_exterior (hn : 0 < n)
    (u v w : RoundDomain n) {B C D : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C)
    (hw : ∀ᵐ x ∂round n, |roundH2Value w x| ≤ D) :
    ∃ (a : Form n) (da : Two n),
      (a =ᵐ[round n] fun x => (roundH2Value u x*roundH2Value v x) • roundH2Gradient w x) ∧
      (da =ᵐ[round n] fun x =>
        roundH2Value v x • wedgeComponents (roundH2Gradient u x) (roundH2Gradient w x)+
        roundH2Value u x • wedgeComponents (roundH2Gradient v x) (roundH2Gradient w x)) ∧
      Exterior a da := by
  obtain ⟨z,hZ,hDZ,-⟩ := bounded_round_graph_product hn u v hB hC hu hv
  have hz : ∀ᵐ x ∂round n, |roundH2Value z x| ≤ B*C := by
    filter_upwards [hZ,hu,hv] with x hx hy hz
    rw [hx,abs_mul]
    exact mul_le_mul hy hz (abs_nonneg _) hB
  obtain ⟨a,da,ha,hda,hExt⟩ := bounded_round_graph_exterior_product hn z w
    (mul_nonneg hB hC) hD hz hw
  refine ⟨a,da,?_,?_,hExt⟩
  · filter_upwards [ha,hZ] with x ha hz
    rw [ha,hz]
  · filter_upwards [hda,hDZ] with x hd hz
    rw [hd,hz,wedgeComponents_add_left,wedgeComponents_scale_left,wedgeComponents_scale_left]

/-- The antisymmetric product one-form `u dv - v du` on the
physical graph has exterior derivative twice the round wedge. -/
theorem bounded_round_graph_antisymmetric_exterior (hn : 0 < n)
    (u v : RoundDomain n) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : ∀ᵐ x ∂round n, |roundH2Value u x| ≤ B)
    (hv : ∀ᵐ x ∂round n, |roundH2Value v x| ≤ C) :
    ∃ (q : Form n) (dq : Two n),
      (q =ᵐ[round n] fun x => roundH2Value u x • roundH2Gradient v x-
        roundH2Value v x • roundH2Gradient u x) ∧
      (dq =ᵐ[round n] fun x => (2:ℝ) • wedgeComponents (roundH2Gradient u x) (roundH2Gradient v x)) ∧
      Exterior q dq := by
  obtain ⟨a,da,ha,hda,hExt⟩ := bounded_round_graph_exterior_product hn u v hB hC hu hv
  obtain ⟨b,db,hb,hdb,hExt'⟩ := bounded_round_graph_exterior_product hn v u hC hB hv hu
  have haE := exterior_iff_mem_closedGraph.mp hExt
  have hbE := exterior_iff_mem_closedGraph.mp hExt'
  have hE : Exterior (a-b) (da-db) :=
    exterior_iff_mem_closedGraph.mpr ((smoothExteriorGraph n).topologicalClosure.sub_mem haE hbE)
  refine ⟨a-b,da-db,?_,?_,hE⟩
  · filter_upwards [Lp.coeFn_sub a b,ha,hb] with x h x₁ x₂
    rw [h,Pi.sub_apply,x₁,x₂]
  · filter_upwards [Lp.coeFn_sub da db,hda,hdb] with x h x₁ x₂
    rw [h,Pi.sub_apply,x₁,x₂]
    let y := roundH2Gradient u x
    let z := roundH2Gradient v x
    have hRev : wedgeComponents z y = -wedgeComponents y z := by
      ext ⟨i,j⟩
      let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
      change ⟪e j,⟪z,e i⟫_ℝ • y⟫_ℝ-⟪e i,⟪z,e j⟫_ℝ • y⟫_ℝ =
        -(⟪e j,⟪y,e i⟫_ℝ • z⟫_ℝ-⟪e i,⟪y,e j⟫_ℝ • z⟫_ℝ)
      simp only [real_inner_smul_right]
      rw [real_inner_comm y (e j),real_inner_comm y (e i),real_inner_comm z (e i),real_inner_comm z (e j)]
      ring
    change wedgeComponents y z-wedgeComponents z y=(2:ℝ) • wedgeComponents y z
    rw [hRev,sub_neg_eq_add,two_smul]

end YauGap.Endpoint
