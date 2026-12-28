module
public import Mathlib
@[expose] public section
noncomputable section
open scoped InnerProductSpace
open Set Filter Topology TopologicalSpace Function

namespace PTZ.R564R566
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A strict pair of nested closed Hilbert subspaces has a genuine normalized
orthogonal difference vector. -/
theorem nested_strict_unit {L U : Submodule ℂ E} (hLU : L≤U)
    (hClosed : IsClosed (L : Set E)) (hne : L≠U) :
    ∃ z:E,z∈U ∧ z∈Lᗮ ∧ ‖z‖=1 := by
  classical
  letI : CompleteSpace L := hClosed.isComplete.completeSpace_coe
  have hnot : ¬ U≤L := fun h=>hne (le_antisymm hLU h)
  change ¬∀ x:E,x∈U → x∈L at hnot
  push_neg at hnot
  obtain ⟨x,hx,hxL⟩ := hnot
  obtain ⟨y,hy,z,hz,he⟩ := L.exists_add_mem_mem_orthogonal x
  have hzU : z∈U := by
    have h := U.sub_mem hx (hLU hy)
    rw [he,add_sub_cancel_left] at h
    exact h
  have hzne : z≠0 := by intro h; apply hxL; simpa [h,he] using hy
  let v : E := ((‖z‖:ℂ)⁻¹) • z
  refine ⟨v,U.smul_mem _ hzU,Lᗮ.smul_mem _ hz,?_⟩
  have hp := norm_pos_iff.mpr hzne
  simp [v,norm_smul,Real.norm_of_nonneg hp.le,hp.ne']

/-- The exact countable set of nonzero orthogonal differences for a real ordered
nest of closed subspaces, as used in the measurable parameter induction. -/
theorem nested_jump_countable [SeparableSpace E] (L U : ℝ→Submodule ℂ E)
    (hLU : ∀ u,L u≤U u) (hClosed : ∀ u,IsClosed (L u : Set E))
    (hNested : ∀ u v,u<v → U v≤L u) :
    Set.Countable {u:ℝ | L u≠U u} := by
  classical
  let J : Set ℝ := {u | L u≠U u}
  have hUnit : ∀ u:J,∃ z:E,z∈U u.val ∧ z∈(L u.val)ᗮ ∧ ‖z‖=1 :=
    fun u=>nested_strict_unit (hLU u.val) (hClosed u.val) u.property
  choose z hzU hzL hNorm using hUnit
  have hdist : ∀ u v:J,u≠v → 1<dist (z u) (z v) := by
    intro u v huv
    have hne : u.val≠v.val := fun h=>huv (Subtype.ext h)
    have hi : ⟪z u,z v⟫_ℂ=0 := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact (Submodule.mem_orthogonal' _ _).mp (hzL u) _ (hNested _ _ h (hzU v))
      · exact (Submodule.mem_orthogonal _ _).mp (hzL v) _ (hNested _ _ h (hzU u))
    rw [dist_eq_norm]
    have hh := norm_sub_sq (𝕜:=ℂ) (z u) (z v)
    rw [hi,hNorm,hNorm] at hh
    have hnn : 0≤‖z u-z v‖ := norm_nonneg _
    norm_num at hh
    nlinarith
  have hpair : Pairwise (Disjoint on (fun u:J=>Metric.ball (z u) (1/2))) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : dist x (z u)<1/2 := Metric.mem_ball.mp hx
    have hy' : dist x (z v)<1/2 := Metric.mem_ball.mp hy
    have hh := dist_triangle (z u) x (z v)
    rw [dist_comm (z u) x] at hh
    linarith [hdist u v huv]
  haveI : Countable J := hpair.countable_of_isOpen_disjoint
    (fun _=>Metric.isOpen_ball) (fun u=>⟨z u,Metric.mem_ball_self (by norm_num)⟩)
  exact countable_coe_iff.mp inferInstance

end PTZ.R564R566
