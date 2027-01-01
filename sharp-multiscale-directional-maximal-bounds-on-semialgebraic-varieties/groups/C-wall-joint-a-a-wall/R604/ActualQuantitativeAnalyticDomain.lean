module
public import R604.ActualQuantitativeAnalyticGraph

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem graph_analytic_of_local_branch_domain {g G:ℝ→ℝ}{S:Set ℝ}{t:ℝ}{a:SAExpr 2}
    (ht:t∈S)(hGraph:a.denotation=scalarGraphOn g S)
    (hEq:G t=g t)(hA:AnalyticAt ℝ G t)
    (hSign:∀p∈a.atoms,∀ᶠu in 𝓝 t,
      (saEval p (scalarGraphPoint u (G u))=0↔saEval p (scalarGraphPoint t (G t))=0)∧
      (0<saEval p (scalarGraphPoint u (G u))↔0<saEval p (scalarGraphPoint t (G t)))):
    AnalyticAt ℝ g t:=by
  have htG:a.holds (scalarGraphPoint t (G t)):=by
    change scalarGraphPoint t (G t)∈a.denotation
    rw [hGraph,hEq]
    exact ⟨t,ht,rfl⟩
  have hE:=a.eventually_holds_same_atoms hSign
  have hgEq:∀ᶠu in 𝓝 t,g u=G u:=by
    filter_upwards [hE] with u hu
    have hM:scalarGraphPoint u (G u)∈a.denotation:=hu.mpr htG
    rw [hGraph] at hM
    obtain ⟨v,hv,hvEq⟩:=hM
    have huv:u=v:=congrArg (fun z:Ambient 2=>z 0) hvEq
    subst v
    exact (congrArg (fun z:Ambient 2=>z 1) hvEq).symm
  exact hA.congr (hgEq.mono (fun _ hu=>hu.symm))


set_option maxHeartbeats 1200000 in
/-- Actual arbitrary semialgebraic scalar function is analytic outside
a polynomially bounded finite cut. The proof does not assume continuity
or differentiability of the input function. It uses local analytic
simple-root branches and the full Boolean formula to force the actual
single-valued graph onto the branch. The polynomial bound concerns
a fixed scalar graph; uniform joint parameter formula complexity is
not asserted here. -/
theorem actual_quantitative_analytic_graph_domain {g:ℝ→ℝ}{S:Set ℝ}{D:ℕ}
    (hS:SemialgebraicComplexity D (scalarGraphOn g S)):
    ∃T:Finset ℝ,T.card≤scalarAnalyticCutBudget D∧
      ∀t∈S,t∉T→AnalyticAt ℝ g t:=by
  classical
  obtain ⟨a,haSize,haDegree,hA⟩:=hS
  have hS:SemialgebraicComplexity D (scalarGraphOn g S):=⟨a,haSize,haDegree,hA⟩
  obtain ⟨p,hp,hDp,hGraph⟩:=actual_semialgebraic_graph_polynomial hS (scalarGraph_lastCoordinate g S)
  let M:=D^2+D
  let P:=mvToBivariate p
  have hP:P≠0:=by intro h; exact hp (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hDP:bivariateDegreeLE P M:=
    bivariateDegreeLE_mono (mvToBivariate_degree p) (hDp.trans (by dsimp [M];omega))
  let F:=bivariateFactors P
  obtain ⟨V,hV,hVert,hPair⟩:=actual_bivariate_factor_selection_cut hP hDP
  have hAtomDegree:∀q∈a.atoms,bivariateDegreeLE (mvToBivariate q) M:=by
    intro q hq
    exact bivariateDegreeLE_mono (mvToBivariate_degree q) ((a.atoms_degree q hq).trans
      (haDegree.trans (by dsimp [M];omega)))
  have hCuts:∀q:RealBivariate,∃E:Finset ℝ,E.card≤(D+1)*(2*M^2)∧
      (q∈F→0<q.natDegree→∀t y:ℝ,t∉E→bivariateEval q t y=0→
        bivariateEval (bivariateDY q) t y≠0∧
        ∀p∈a.atoms,
          (∀u v,bivariateEval q u v=0→bivariateEval (mvToBivariate p) u v=0)∨
            bivariateEval (mvToBivariate p) t y≠0):=by
    intro q
    by_cases hq:q∈F∧0<q.natDegree
    · obtain ⟨hIrred,hDQ⟩:=bivariateFactors_properties hP hDP hq.1
      obtain ⟨E₀,hE₀,H₀⟩:=bivariate_projection_cut hDQ (bivariateDY_degree hDQ)
        (Or.inl hq.2.ne') (bivariate_derivative_coprime hIrred hq.2)
      have hAtomCut:∀p:MvPolynomial (Fin 2) ℝ,∃E:Finset ℝ,E.card≤2*M^2∧
        (p∈a.atoms→∀t y:ℝ,t∉E→bivariateEval q t y=0→
          (∀u v,bivariateEval q u v=0→bivariateEval (mvToBivariate p) u v=0)∨
            bivariateEval (mvToBivariate p) t y≠0):=by
        intro p
        by_cases hp:p∈a.atoms
        · rcases actual_irreducible_branch_cut hIrred hq.2 hDQ (hAtomDegree p hp) with hId|⟨E,hE,H⟩
          · exact ⟨∅,by simp,fun _ _ _ _ _=>Or.inl hId⟩
          · refine ⟨E,hE,fun _ t y ht hR=>Or.inr ?_⟩
            exact fun hz=>ht (H t y hR hz)
        · exact ⟨∅,by simp,fun h=>False.elim (hp h)⟩
      choose T hT HT using hAtomCut
      let E:=E₀∪a.atoms.biUnion T
      have hE:E.card≤(D+1)*(2*M^2):=by
        apply (Finset.card_union_le _ _).trans
        have hU:(a.atoms.biUnion T).card≤D*(2*M^2):=by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_sum (fun p _=>hT p)).trans
          rw [Finset.sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ (a.atoms_card.trans haSize)
        rw [Nat.add_mul,one_mul]
        omega
      refine ⟨E,hE,fun _ _ t y ht hR=>⟨?_,?_⟩⟩
      · exact fun h=>ht (Finset.mem_union_left _ (H₀ t y hR h))
      · intro p hp
        exact HT p hp t y (fun hz=>ht (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩))) hR
    · exact ⟨∅,by simp,fun h₁ h₂=>False.elim (hq ⟨h₁,h₂⟩)⟩
  choose E hE HE using hCuts
  let T:=V∪F.biUnion E
  have hT:T.card≤scalarAnalyticCutBudget D:=by
    unfold scalarAnalyticCutBudget
    change T.card≤(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*((D+1)*(2*M^2))
    apply (Finset.card_union_le _ _).trans
    apply Nat.add_le_add hV
    apply Finset.card_biUnion_le.trans
    apply (Finset.sum_le_sum (fun q _=>hE q)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (bivariateFactors_card hP hDP)
  refine ⟨T,hT,?_⟩
  intro t ht hNo
  have hRoot:bivariateEval P t (g t)=0:=by
    rw [show P=mvToBivariate p from rfl,mvToBivariate_eval]
    exact hGraph _ ⟨t,ht,rfl⟩
  obtain ⟨q,hq,hqRoot⟩:=bivariateFactors_root hP hRoot
  have hDeg:0<q.natDegree:=by
    by_contra! h
    exact hNo (Finset.mem_union_left _ (hVert q hq t (g t) (by omega) hqRoot))
  have hSigns:=HE q hq hDeg t (g t)
    (fun hz=>hNo (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hz⟩))) hqRoot
  obtain ⟨G,hG,hAnalytic,hGroot,hUnique⟩:=actual_analytic_simple_root q t (g t) hqRoot hSigns.1
  apply graph_analytic_of_local_branch_domain ht hA hG hAnalytic
  intro p hp
  have hS:(∀u v,bivariateEval q u v=0→bivariateEval (mvToBivariate p) u v=0)∨
        bivariateEval (mvToBivariate p) t (G t)≠0:=by rw [hG];exact hSigns.2 p hp
  have H:=bivariateBranch_atom_local_sign hAnalytic.continuousAt hGroot hS
  exact H.mono (fun u hu=>by simpa [mvToBivariate_eval,saEval,scalarGraphPoint] using hu)


end
end R604
