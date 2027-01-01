module
public import R604.ActualLocalCutImageComponents

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem continuousOn_scalarGraphPoint {g:ℝ→ℝ}{S:Set ℝ}(hg:ContinuousOn g S):
    ContinuousOn (fun t=>scalarGraphPoint t (g t)) S:=by
  apply (PiLp.continuous_toLp 2 (fun _:Fin 2=>ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · exact continuousOn_id
  · exact hg

def scalarGraphBranchBudget (D L:ℕ):ℕ:=
  let M:=D^2
  2*(factorRootContinuationBudget (D^2+D) D + scalarAnalyticCutBudget D +
      (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1)

/-- Exact mixed degree branch count for an arbitrary semialgebraic
single-valued planar graph, even disconnected domains and jumps
in the scalar function. No continuity premise is assumed. -/
theorem actual_semialgebraic_scalar_graph_branch_count {g:ℝ→ℝ}{J:Set ℝ}{D L:ℕ}
    (hJ:SemialgebraicComplexity D (scalarGraphOn g J))
    (Q:MvPolynomial (Fin 2) ℝ)(hQ:Q.totalDegree≤L):
    let Y:={z∈scalarGraphOn g J|saEval Q z≠0}
    Finite (actualTopologicalComponents Y)∧
      Nat.card (actualTopologicalComponents Y)≤scalarGraphBranchBudget D L:=by
  classical
  obtain ⟨a,ha,hDa,hGraph⟩:=hJ
  have hJ:SemialgebraicComplexity D (scalarGraphOn g J):=⟨a,ha,hDa,hGraph⟩
  have HJ:∀t:ℝ,(∃y:ℝ,a.holds (scalarGraphPoint t y))↔t∈J:=by
    intro t
    constructor
    · rintro ⟨y,hy⟩
      change scalarGraphPoint t y∈a.denotation at hy
      rw [hGraph] at hy
      obtain ⟨u,hu,he⟩:=hy
      have htu:t=u:=congrArg (fun z:Ambient 2=>z 0) he
      exact htu.symm ▸ hu
    · intro ht
      refine ⟨g t,?_⟩
      change scalarGraphPoint t (g t)∈a.denotation
      rw [hGraph]
      exact ⟨t,ht,rfl⟩
  obtain ⟨T₀,hT₀,hDom⟩:=actual_bivariate_projection_local a D ha hDa
  have hLocal:∀t:ℝ,t∉T₀→∀ᶠu in 𝓝 t,u∈J↔t∈J:=by
    intro t ht
    exact (hDom t ht).mono (fun u hu=>(HJ u).symm.trans (hu.trans (HJ t)))
  obtain ⟨T₁,hT₁,hAn⟩:=actual_quantitative_analytic_graph_domain hJ
  obtain ⟨p,hp,hDp,hRoot⟩:=actual_semialgebraic_graph_polynomial hJ (scalarGraph_lastCoordinate g J)
  let M:=D^2
  let P:=mvToBivariate p
  let W:=mvToBivariate Q
  have hP:P≠0:=by intro hz;exact hp (mvToBivariate_injective (hz.trans (map_zero _).symm))
  have hDP:bivariateDegreeLE P M:=bivariateDegreeLE_mono (mvToBivariate_degree p) hDp
  have hDW:bivariateDegreeLE W L:=bivariateDegreeLE_mono (mvToBivariate_degree Q) hQ
  have hRoot':∀t∈J,bivariateEval P t (g t)=0:=by
    intro t ht
    rw [show P=mvToBivariate p from rfl,mvToBivariate_saEval]
    exact hRoot _ ⟨t,ht,rfl⟩
  obtain ⟨T₂,hT₂,hWall⟩:=actual_mixed_curve_cut_roster hP hDP hDW
  let T:=T₀∪(T₁∪T₂)
  let S:={t∈J|bivariateEval W t (g t)≠0}
  let F:=fun t=>scalarGraphPoint t (g t)
  have hY:F '' S={z∈scalarGraphOn g J|saEval Q z≠0}:=by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht.1,rfl⟩,by simpa [W,mvToBivariate_saEval] using ht.2⟩
    · rintro ⟨⟨t,ht,rfl⟩,hq⟩
      exact ⟨t,⟨ht,by simpa [W,mvToBivariate_saEval] using hq⟩,rfl⟩
  have hT:T.card≤factorRootContinuationBudget (D^2+D) D + scalarAnalyticCutBudget D+
      (2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L):=by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hT₀
        ((Finset.card_union_le _ _).trans (Nat.add_le_add hT₁ hT₂))) |>.trans_eq (by ring)
  have H:=actual_component_bound_localCutImage T S F (by
    intro x hx y hy hxy hLabel
    rcases lt_or_eq_of_le hxy with hlt|rfl
    · have hNo:=cutLabel_equal_no_root hlt hLabel
      have hI:Icc x y⊆J:=by
        intro z hz
        have H:=actual_cut_constancy hLocal isPreconnected_Icc
          (fun t ht hT=>hNo t ht (Finset.mem_union_left _ hT))
          (show x∈Icc x y from ⟨le_rfl,hxy⟩) hz
        exact H.mp hx.1
      have hC:ContinuousOn g (Icc x y):=by
        intro z hz
        exact (hAn z (hI hz) (fun hT=>hNo z hz (Finset.mem_union_right _ (Finset.mem_union_left _ hT)))).continuousAt.continuousWithinAt
      refine ⟨?_,continuousOn_scalarGraphPoint hC⟩
      intro z hz
      exact ⟨hI hz,hWall x y hlt (fun t ht hT=>hNo t ht (Finset.mem_union_right _ (Finset.mem_union_right _ hT)))
        g hC (fun t ht=>hRoot' t (hI ht)) hx.2 z hz⟩
    · rw [Icc_self]
      exact ⟨by simpa using hx,continuousOn_singleton F x⟩)
  rw [hY] at H
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hT _))⟩

end
end R604
