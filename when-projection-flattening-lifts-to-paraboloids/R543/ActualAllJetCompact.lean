module

public import R543.ActualCurveTangentMass
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem allNormals_span {d:ℕ}{ι:Type*}(v:ι→EVec d)
    (H:∀θ:EVec d,‖θ‖=1→∃i,⟪θ,v i⟫≠0):
    Submodule.span ℝ (Set.range v)=⊤ :=by
  apply Submodule.orthogonal_eq_bot_iff.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  by_contra hz
  let θ:=‖w‖⁻¹•w
  have hθ:‖θ‖=1:=by
    unfold θ
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  obtain ⟨i,hi⟩:=H θ hθ
  have hOrth:⟪w,v i⟫=0:=by
    rw [Submodule.mem_orthogonal'] at hw
    exact hw _ (Submodule.subset_span (mem_range_self i))
  apply hi
  simp [θ,real_inner_smul_left,hOrth]

theorem span_allNormals {d:ℕ}{ι:Type*}(v:ι→EVec d)
    (hv:Submodule.span ℝ (Set.range v)=⊤):
    ∀θ:EVec d,‖θ‖=1→∃i,⟪θ,v i⟫≠0 :=by
  intro θ hθ
  by_contra! h
  have hor:θ∈(Submodule.span ℝ (Set.range v))ᗮ:=by
    rw [Submodule.mem_orthogonal']
    intro z hz
    exact Submodule.span_induction (p:=fun y _=>⟪θ,y⟫=0)
      (fun y hy=>by obtain ⟨i,rfl⟩:=hy;exact h i) (by simp)
      (fun x y _ _ hx hy=>by simp [inner_add_right,hx,hy])
      (fun c y _ hy=>by simp [real_inner_smul_right,hy]) hz
  rw [hv,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hor
  simp [hor] at hθ

/-- Literal equivalence for compact smooth curves: all-order pointwise
span iff a single finite order suffices, using compact normal sphere. -/
theorem smooth_allJets_finiteType {d:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hab:a< b)
    (hγ:∀k:ℕ,ContDiffOn ℝ k γ (Icc a b))
    (hSpan:∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t))=⊤):
    ∃k:ℕ,2≤ k ∧ finiteTypeCurve γ a b k :=by
  let S:=Icc a b ×ˢ sphere (0:EVec d) 1
  let U (j:ℕ):Set (ℝ×EVec d):={p| |⟪p.2,curveJet γ a b (j+1) (clampReal a b p.1)⟫| > 0}
  have hopen (j:ℕ):IsOpen (U j):=by
    have hC:Continuous (fun x:ℝ=>curveJet γ a b (j+1) (clampReal a b x)):=
      (curveJet_continuousOn γ hab (hγ (j+1)) le_rfl).comp_continuous (clampReal_continuous a b) (clampReal_mem hab.le)
    exact isOpen_lt continuous_const (continuous_snd.inner (hC.comp continuous_fst)).abs
  have hcover:S⊆⋃j,U j:=by
    intro p hp
    have hθ:‖p.2‖=1:=by simpa [mem_sphere,dist_zero_right] using hp.2
    obtain ⟨j,hj⟩:=span_allNormals _ (hSpan p.1 hp.1) p.2 hθ
    refine mem_iUnion.mpr ⟨j,?_⟩
    change 0< |⟪p.2,curveJet γ a b (j+1) (clampReal a b p.1)⟫|
    rw [clampReal_eq hp.1]
    exact abs_pos.mpr hj
  obtain ⟨I,hI⟩:=(isCompact_Icc.prod (isCompact_sphere (0:EVec d) 1)).elim_finite_subcover U hopen hcover
  let k:=max 2 (I.sup id+1)
  refine ⟨k,le_max_left _ _,hab,hγ k,?_⟩
  intro t ht
  apply allNormals_span
  intro θ hθ
  have hp:(t,θ)∈S:=⟨ht,by simpa [mem_sphere,dist_zero_right] using hθ⟩
  obtain ⟨j,hj,hj'⟩:=mem_iUnion₂.mp (hI hp)
  have hjk:j< k:=lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)) (le_max_right _ _)
  refine ⟨⟨j,hjk⟩,?_⟩
  change 0< |⟪θ,curveJet γ a b (j+1) (clampReal a b t)⟫| at hj'
  rw [clampReal_eq ht] at hj'
  exact abs_pos.mp hj'

theorem finiteType_allJets {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k):
    ∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t))=⊤ :=by
  intro t ht
  apply allNormals_span
  intro θ hθ
  obtain ⟨i,hi⟩:=unit_normal_nonzero_jet γ hγ t ht θ hθ
  exact ⟨i.val,abs_pos.mp hi⟩

end
end R543.Actual
