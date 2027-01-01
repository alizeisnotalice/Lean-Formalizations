module
public import R604.ActualWallVerticalFiber

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def planarCurveBranchBudget (D L:ℕ):ℕ:=
  let M:=D^2+D
  (M+1+factorRootContinuationBudget M D) *
    (2*(factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1) +
      2*((D+3)*(D+L)+1))

/-- Complete planar dimension-at-most-one case of the original
branch count. Actual arbitrary Boolean semialgebraic carriers,
not assumed prepared, continuous, or graphs. The bound is
polynomial in D and linear in the independent wall degree L. -/
theorem actual_planar_curve_branch_count {Y:Set (Ambient 2)}{D L:ℕ}
    (hY:SemialgebraicComplexity D Y)(hEmpty:interior Y=∅)
    (Q:MvPolynomial (Fin 2) ℝ)(hQ:Q.totalDegree≤L):
    let Z:={z∈Y|saEval Q z≠0}
    Finite (actualTopologicalComponents Z)∧
      Nat.card (actualTopologicalComponents Z)≤planarCurveBranchBudget D L:=by
  classical
  obtain ⟨a,ha,hDa,hYeq⟩:=hY
  obtain ⟨p,hp,hDp,hP⟩:=actual_semialgebraic_emptyInterior_polynomial
    (show SemialgebraicComplexity D Y from ⟨a,ha,hDa,hYeq⟩) hEmpty
  let M:=D^2+D
  let P:=mvToBivariate p
  let W:=mvToBivariate Q
  have hP0:P≠0:=by intro h;exact hp (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hDM:bivariateDegreeLE P M:=bivariateDegreeLE_mono (mvToBivariate_degree p) (hDp.trans (by dsimp [M];omega))
  have hDW:bivariateDegreeLE W L:=bivariateDegreeLE_mono (mvToBivariate_degree Q) hQ
  have hDA:∀q∈a.atoms,bivariateDegreeLE (mvToBivariate q) M:=by
    intro q hq
    exact bivariateDegreeLE_mono (mvToBivariate_degree q) ((a.atoms_degree q hq).trans
      (hDa.trans (by dsimp [M];omega)))
  obtain ⟨T,hT,hRoot,hLocal⟩:=actual_rankedRoot_local a hP0 hDM ha hDA
  let I:Finset (ℕ⊕ℝ):=(Finset.range (M+1)).image Sum.inl∪T.image Sum.inr
  let F:ℕ⊕ℝ→Set (Ambient 2):=Sum.elim (fun k=>rankedGraphWallSet a P W k T) (wallVerticalFiber a Q)
  let N:=2*(factorRootContinuationBudget M D+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*(2*M*L)+1) +
      2*((D+3)*(D+L)+1)
  have hCases:∀i:ℕ⊕ℝ,Finite (actualTopologicalComponents (F i))∧
      Nat.card (actualTopologicalComponents (F i))≤N:=by
    intro i
    cases i with
    | inl k =>
      have H:=actual_rankGraph_wall_components hP0 hDM hDW T hT hRoot hLocal k
      exact ⟨H.1,H.2.trans (Nat.le_add_right _ _)⟩
    | inr t =>
      have H:=actual_wall_vertical_fiber_count a Q t D L ha hDa hQ
      exact ⟨H.1,H.2.trans (Nat.le_add_left _ _)⟩
  have hZ:(⋃i∈I,F i)={z∈Y|saEval Q z≠0}:=by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi,hzi⟩:=mem_iUnion₂.mp hz
      cases i with
      | inr t=>
        obtain ⟨y,hy,rfl⟩:=hzi
        exact ⟨hYeq ▸ hy.1,hy.2⟩
      | inl k=>
        obtain ⟨t,ht,rfl⟩:=hzi
        obtain ⟨r,hr,hRank,hTruth⟩:=ht.2.1
        have H:bivariateRankFunction P k t=r:=rankedRootValue_eq hr hRank
        change scalarGraphPoint t (bivariateRankFunction P k t)∈_
        rw [H]
        exact ⟨hYeq ▸ hTruth,by simpa [W,mvToBivariate_saEval,H] using ht.2.2⟩
    · intro hz
      let t:=z 0
      let y:=z 1
      have hzEq:z=scalarGraphPoint t y:=by
        ext j
        fin_cases j <;> rfl
      rw [hzEq] at hz ⊢
      have haZ:a.holds (scalarGraphPoint t y):=by
        change scalarGraphPoint t y∈a.denotation
        rw [hYeq]
        exact hz.1
      by_cases hNo:t∈T
      · refine mem_iUnion₂.mpr ⟨Sum.inr t,Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hNo),?_⟩
        exact ⟨y,⟨haZ,hz.2⟩,rfl⟩
      · have hpZ:bivariateEval P t y=0:=by
          rw [show P=mvToBivariate p from rfl,mvToBivariate_saEval]
          exact hP _ hz.1
        have hr:y∈bivariateRealRoots P t:=(hRoot t hNo y).mp hpZ
        let k:=realRootRank (bivariateRealRoots P t) y
        have hK:k≤M:=
          (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
            ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans hDM.1)))
        have hG:bivariateRankGraph a P k t:=⟨y,hr,rfl,haZ⟩
        have hE:bivariateRankFunction P k t=y:=rankedRootValue_eq hr rfl
        refine mem_iUnion₂.mpr ⟨Sum.inl k,Finset.mem_union_left _
          (Finset.mem_image_of_mem Sum.inl (Finset.mem_range.mpr (Nat.lt_succ_of_le hK))),?_⟩
        refine ⟨t,⟨hNo,hG,?_⟩,by
          change scalarGraphPoint t (bivariateRankFunction P k t)=scalarGraphPoint t y
          rw [hE]⟩
        rw [hE,show W=mvToBivariate Q from rfl,mvToBivariate_saEval]
        exact hz.2
  have hCard:I.card≤M+1+factorRootContinuationBudget M D:=by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans_eq (Finset.card_range _))
      (Finset.card_image_le.trans hT))
  have H:=actual_components_finite_union I F N (fun i _=>(hCases i).1) (fun i _=>(hCases i).2)
  rw [hZ] at H
  exact ⟨H.1,H.2.trans (Nat.mul_le_mul_right N hCard)⟩

end
end R604
