module
public import R604.ActualLocalRootContinuationProperty

@[expose] public section
namespace R604
open Set Filter Polynomial UniqueFactorizationMonoid
open scoped Topology
noncomputable section

def factorRootContinuationBudget (M D:ℕ):ℕ:=
  M+(2*M)*M+(2*M)^2*(2*M^2)+(2*M)*((D+1)*(2*M^2))

theorem bivariate_factor_root_lifts {p q:RealBivariate}(hq:q∈bivariateFactors p)
    {t y:ℝ}(hz:bivariateEval q t y=0):bivariateEval p t y=0:=by
  obtain ⟨r,hr⟩:=dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hq)
  rw [hr,bivariateEval_mul,hz,zero_mul]

set_option maxHeartbeats 1500000 in
/-- Polynomially many real base cuts suffice for local analytic
root continuation and local sign stability of every given atom,
even when the original polynomial has repeated or vertical factors. -/
theorem actual_factor_root_continuation_cut {P:RealBivariate}{M D:ℕ}
    (hP:P≠0)(hDP:bivariateDegreeLE P M)
    (A:Finset RealBivariate)(hA:A.card≤D)(hDA:∀p∈A,bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤factorRootContinuationBudget M D∧
      ∀t:ℝ,t∉T→P.leadingCoeff.eval t≠0∧
        ∃G:ℝ→ℝ→ℝ,
          (∀y∈(bivariateAt P t).roots.toFinset,
            G y t=y∧AnalyticAt ℝ (G y) t∧
            ∀p∈A,∀ᶠu in 𝓝 t,
              (bivariateEval p u (G y u)=0↔bivariateEval p t y=0)∧
              (0<bivariateEval p u (G y u)↔0<bivariateEval p t y))∧
          ∀ᶠu in 𝓝 t,∀y:ℝ,bivariateEval P u y=0↔
            ∃r∈(bivariateAt P t).roots.toFinset,y=G r u:=by
  classical
  let F:=bivariateFactors P
  obtain ⟨V,hV,hVert,hPair⟩:=actual_bivariate_factor_selection_cut hP hDP
  have hCuts:∀q:RealBivariate,∃E:Finset ℝ,E.card≤(D+1)*(2*M^2)∧
      (q∈F→0<q.natDegree→∀t y:ℝ,t∉E→bivariateEval q t y=0→
        bivariateEval (bivariateDY q) t y≠0∧
        ∀p∈A,
          (∀u v,bivariateEval q u v=0→bivariateEval p u v=0)∨
            bivariateEval p t y≠0):=by
    intro q
    by_cases hq:q∈F∧0<q.natDegree
    · obtain ⟨hIrred,hDQ⟩:=bivariateFactors_properties hP hDP hq.1
      obtain ⟨E₀,hE₀,H₀⟩:=bivariate_projection_cut hDQ (bivariateDY_degree hDQ)
        (Or.inl hq.2.ne') (bivariate_derivative_coprime hIrred hq.2)
      have hAtomCut:∀p:RealBivariate,∃E:Finset ℝ,E.card≤2*M^2∧
        (p∈A→∀t y:ℝ,t∉E→bivariateEval q t y=0→
          (∀u v,bivariateEval q u v=0→bivariateEval p u v=0)∨
            bivariateEval p t y≠0):=by
        intro p
        by_cases hp:p∈A
        · rcases actual_irreducible_branch_cut hIrred hq.2 hDQ (hDA p hp) with hId|⟨E,hE,H⟩
          · exact ⟨∅,by simp,fun _ _ _ _ _=>Or.inl hId⟩
          · refine ⟨E,hE,fun _ t y ht hR=>Or.inr ?_⟩
            exact fun hz=>ht (H t y hR hz)
        · exact ⟨∅,by simp,fun h=>False.elim (hp h)⟩
      choose T hT HT using hAtomCut
      let E:=E₀∪A.biUnion T
      have hE:E.card≤(D+1)*(2*M^2):=by
        apply (Finset.card_union_le _ _).trans
        have hU:(A.biUnion T).card≤D*(2*M^2):=by
          apply Finset.card_biUnion_le.trans
          apply (Finset.sum_le_sum (fun p _=>hT p)).trans
          rw [Finset.sum_const,nsmul_eq_mul]
          exact Nat.mul_le_mul_right _ hA
        rw [Nat.add_mul,one_mul]
        omega
      refine ⟨E,hE,fun _ _ t y ht hR=>⟨?_,?_⟩⟩
      · exact fun h=>ht (Finset.mem_union_left _ (H₀ t y hR h))
      · intro p hp
        exact HT p hp t y (fun hz=>ht (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩))) hR
    · exact ⟨∅,by simp,fun h₁ h₂=>False.elim (hq ⟨h₁,h₂⟩)⟩
  choose E hE HE using hCuts
  let L:=P.leadingCoeff.roots.toFinset
  let T:=L∪(V∪F.biUnion E)
  have hL:L.card≤M:=(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hDP.2 P.natDegree))
  have hT:T.card≤factorRootContinuationBudget M D:=by
    unfold factorRootContinuationBudget
    have hU:(F.biUnion E).card≤(2*M)*((D+1)*(2*M^2)):=by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_sum (fun q _=>hE q)).trans
      rw [Finset.sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (bivariateFactors_card hP hDP)
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hL
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hV hU))) |>.trans_eq (by ring)
  refine ⟨T,hT,?_⟩
  intro t hNo
  have hLead:P.leadingCoeff.eval t≠0:=by
    intro h
    exact hNo (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hP)).mpr h)))
  refine ⟨hLead,?_⟩
  refine actual_local_root_continuation_with_property P t hLead (fun y g=>∀p∈A,∀ᶠu in 𝓝 t,
    (bivariateEval p u (g u)=0↔bivariateEval p t y=0)∧
    (0<bivariateEval p u (g u)↔0<bivariateEval p t y)) ?_
  intro y hy
  obtain ⟨q,hq,hqRoot⟩:=bivariateFactors_root hP hy
  have hDeg:0<q.natDegree:=by
    by_contra! h
    exact hNo (Finset.mem_union_right _ (Finset.mem_union_left _
      (hVert q hq t y (by omega) hqRoot)))
  have hSigns:=HE q hq hDeg t y (fun hz=>hNo (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hz⟩)))) hqRoot
  obtain ⟨G,hG,hAnalytic,hGroot,hUnique⟩:=actual_analytic_simple_root q t y hqRoot hSigns.1
  refine ⟨G,hG,hAnalytic,?_,?_,?_⟩
  · intro p hp
    have hS:(∀u v,bivariateEval q u v=0→bivariateEval p u v=0)∨bivariateEval p t (G t)≠0:=by
      rw [hG];exact hSigns.2 p hp
    exact (bivariateBranch_atom_local_sign hAnalytic.continuousAt hGroot hS).mono
      (fun u hu=>by simpa [hG] using hu)
  · exact hGroot.mono (fun u hu=>bivariate_factor_root_lifts hq hu)
  · have hOther:∀ᶠz:ℝ×ℝ in 𝓝 (t,y),∀r∈F.filter (fun r=>r≠q),bivariateEval r z.1 z.2≠0:=by
      apply (eventually_all_finset _).mpr
      intro r hr
      have hr':=Finset.mem_filter.mp hr
      have hneq:bivariateEval r t y≠0:=by
        intro h
        exact hNo (Finset.mem_union_right _ (Finset.mem_union_left _
          (hPair q hq r hr'.1 hr'.2.symm hDeg t y hqRoot h)))
      exact (bivariateEval_continuous r).continuousAt.eventually_ne hneq
    filter_upwards [hOther,hUnique] with z hO hU
    intro hz
    obtain ⟨r,hr,hR⟩:=bivariateFactors_root hP hz
    have he:r=q:=by
      by_contra hn
      exact hO r (Finset.mem_filter.mpr ⟨hr,hn⟩) hR
    subst r
    exact hU hR

end
end R604
