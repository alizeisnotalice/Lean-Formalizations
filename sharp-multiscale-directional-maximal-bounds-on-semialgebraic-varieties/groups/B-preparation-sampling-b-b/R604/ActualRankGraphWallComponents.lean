module
public import R604.ActualComponentFiniteUnion

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def rankedGraphWallSet (a:SAExpr 2)(P Q:RealBivariate)(k:ℕ)(T:Finset ℝ):Set (Ambient 2):=
  (fun t=>scalarGraphPoint t (bivariateRankFunction P k t)) ''
    {t|t∉T∧bivariateRankGraph a P k t∧bivariateEval Q t (bivariateRankFunction P k t)≠0}

theorem actual_rankGraph_wall_components {a:SAExpr 2}{P Q:RealBivariate}{M L D:ℕ}
    (hP:P≠0)(hDP:bivariateDegreeLE P M)(hDQ:bivariateDegreeLE Q L)
    (T:Finset ℝ)(hT:T.card≤factorRootContinuationBudget M D)
    (hRoot:∀t:ℝ,t∉T→∀y:ℝ,bivariateEval P t y=0↔y∈bivariateRealRoots P t)
    (hLocal:∀k:ℕ,∀t:ℝ,t∉T→
        (∀ᶠu in 𝓝 t,bivariateRankGraph a P k u↔bivariateRankGraph a P k t)∧
        (bivariateRankGraph a P k t→AnalyticAt ℝ (bivariateRankFunction P k) t))
    (k:ℕ):
    Finite (actualTopologicalComponents (rankedGraphWallSet a P Q k T))∧
      Nat.card (actualTopologicalComponents (rankedGraphWallSet a P Q k T))≤
        2*(factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1):=by
  classical
  obtain ⟨T₂,hT₂,hWall⟩:=actual_mixed_curve_cut_roster hP hDP hDQ
  let U:=T∪T₂
  let g:=bivariateRankFunction P k
  let S:={t|t∉T∧bivariateRankGraph a P k t∧bivariateEval Q t (g t)≠0}
  let F:=fun t=>scalarGraphPoint t (g t)
  have hUT:U.card≤factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L):=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hT hT₂) |>.trans_eq (by ring)
  have H:=actual_component_bound_localCutImage U S F (by
    intro x hx y hy hxy hLabel
    rcases lt_or_eq_of_le hxy with hlt|rfl
    · have hNo:=cutLabel_equal_no_root hlt hLabel
      have hNoT:∀t∈Icc x y,t∉T:=fun t ht hz=>hNo t ht (Finset.mem_union_left _ hz)
      have hGraph:∀t∈Icc x y,bivariateRankGraph a P k t:=by
        intro z hz
        have H:=actual_cut_constancy (T:=T) (fun t ht=>(hLocal k t ht).1) isPreconnected_Icc hNoT
          (show x∈Icc x y from ⟨le_rfl,hxy⟩) hz
        exact H.mp hx.2.1
      have hC:ContinuousOn g (Icc x y):=by
        intro z hz
        exact ((hLocal k z (hNoT z hz)).2 (hGraph z hz)).continuousAt.continuousWithinAt
      have hR:∀t∈Icc x y,bivariateEval P t (g t)=0:=by
        intro z hz
        obtain ⟨r,hr,hRank,ha⟩:=hGraph z hz
        have H:g z=r:=rankedRootValue_eq hr hRank
        rw [H]
        exact (hRoot z (hNoT z hz) r).mpr hr
      refine ⟨?_,continuousOn_scalarGraphPoint hC⟩
      intro z hz
      exact ⟨hNoT z hz,hGraph z hz,hWall x y hlt
        (fun t ht hT=>hNo t ht (Finset.mem_union_right _ hT)) g hC hR hx.2.2 z hz⟩
    · rw [Icc_self]
      exact ⟨by simpa using hx,continuousOn_singleton F x⟩)
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hUT _))⟩

end
end R604
