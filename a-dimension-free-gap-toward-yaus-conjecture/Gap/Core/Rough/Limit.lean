module
public import Gap.Core.Rough.Quadratic

/-! # A strong limit in the graph with the actual time-integrated dual cost -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}

theorem Contract.cauchy (h : Contract B D) (hD : 0 < D) (H : Window V T r)
    (hF : MemLp F 2 (law T n)) {G : ℕ → Path n} (hG : ∀ k, Regular V B T (G k))
    {J : ℕ → JetLp n} (ho : ∀ k, Output hn r T (G k) (J k))
    (he : Tendsto (fun k => error T (G k) F) atTop (𝓝 0)) : CauchySeq J := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have ht : Tendsto (fun k => 4*D*error T (G k) F) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul (4*D)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨k,fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  apply (le_abs_self _).trans_lt
  apply abs_lt_of_sq_lt_sq _ hε.le
  have hi' := hk i hi
  have hj' := hk j hj
  have hb : ‖J i-J j‖^2 ≤ D*error T (G i) (G j) :=
    h.difference H (hG i) (hG j) (ho i) (ho j)
  have hs := mul_le_mul_of_nonneg_left (error_bound (hG i).square (hG j).square hF) hD.le
  linarith only [hi',hj',hb,hs]

theorem Contract.limit (h : Contract B D) (hD : 0 < D) (H : Window V T r)
    (hF : MemLp F 2 (law T n)) {G : ℕ → Path n} (hG : ∀ k, Regular V B T (G k))
    {J : ℕ → JetLp n} (ho : ∀ k, Output hn r T (G k) (J k))
    (he : Tendsto (fun k => error T (G k) F) atTop (𝓝 0))
    (hi : Integrable (fun a => (N a)^2) (ticks T)) (hN : ∀ᵐ a ∂ticks T, fits r F N a) :
    ∃ K : JetLp n, K ∈ graph n ∧ Tendsto J atTop (𝓝 K) ∧
      ‖K‖^2 ≤ 2*D*(∫ a,N a^2 ∂ticks T) := by
  obtain ⟨K,hK⟩ := cauchySeq_tendsto_of_complete (h.cauchy hD H hF hG ho he)
  refine ⟨K,(Submodule.isClosed_topologicalClosure _).mem_of_tendsto hK
    (Eventually.of_forall fun k => (ho k).closed),hK,?_⟩
  have ht := ((he.const_add (∫ a,N a^2 ∂ticks T)).const_mul 2).const_mul D
  have hl := le_of_tendsto_of_tendsto' (hK.norm.pow 2) ht
    (fun k => h.approx H (hG k) (ho k) hF hi hN)
  exact hl.trans_eq (by ring)

end YauGap.Rough
