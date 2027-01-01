module
public import R604.ActualRootGapTransport

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem actual_cutFree_curve_sign (a:SAExpr 2){t:ℝ}{g:ℝ→ℝ}
    (hg:ContinuousAt g t)
    (h:bivariateEval (mvToBivariate a.cutPolynomial) t (g t)≠0):
    ∀ᶠu in 𝓝 t,a.holds (scalarGraphPoint u (g u))↔
      a.holds (scalarGraphPoint t (g t)):=by
  apply a.eventually_holds_same_atoms
  intro p hp
  simp only [←mvToBivariate_saEval]
  apply bivariateBranch_atom_local_sign (p:=0) hg
  · exact Filter.Eventually.of_forall (by simp [bivariateEval,bivariateAt])
  · by_cases h0:p=0
    · left
      simp [h0,bivariateEval,bivariateAt]
    · right
      intro hz
      exact h (actual_cut_nonzero_atom a hp h0 hz)

set_option maxHeartbeats 1000000 in
theorem actual_bivariate_projection_local (a:SAExpr 2)(D:ℕ)
    (hSize:a.size≤D)(hDegree:a.degree≤D):
    ∃T:Finset ℝ,T.card≤factorRootContinuationBudget (D^2+D) D∧
      ∀t:ℝ,t∉T→∀ᶠu in 𝓝 t,
        (∃y:ℝ,a.holds (scalarGraphPoint u y))↔
          (∃y:ℝ,a.holds (scalarGraphPoint t y)):=by
  classical
  let P:=mvToBivariate a.cutPolynomial
  let A:=a.atoms.image mvToBivariate
  have hP:P≠0:=by
    intro h
    exact a.cutPolynomial_ne_zero (mvToBivariate_injective (h.trans (map_zero _).symm))
  have hDP:bivariateDegreeLE P (D^2+D):=
    bivariateDegreeLE_mono (mvToBivariate_degree _) (by
      have H:=a.cutPolynomial_degree.trans (Nat.mul_le_mul hSize hDegree)
      simp only [pow_two];omega)
  have hA:A.card≤D:=Finset.card_image_le.trans (a.atoms_card.trans hSize)
  have hDA:∀p∈A,bivariateDegreeLE p (D^2+D):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    apply bivariateDegreeLE_mono (mvToBivariate_degree q)
    have H: q.totalDegree≤D:=(a.atoms_degree q hq).trans hDegree
    omega
  obtain ⟨T,hT,HT⟩:=actual_factor_root_continuation_cut hP hDP A hA hDA
  refine ⟨T,hT,?_⟩
  intro t ht
  obtain ⟨hLead,G,hG,hCov⟩:=HT t ht
  obtain ⟨B,hB,hBound⟩:=actual_local_bivariate_root_bound P t hLead
  let R:=fun u:ℝ=>(bivariateAt P u).roots.toFinset
  let E:=fun u:ℝ=>∃y:ℝ,a.holds (scalarGraphPoint u y)
  have hLeadNear:∀ᶠu in 𝓝 t,P.leadingCoeff.eval u≠0:=
    P.leadingCoeff.continuous.continuousAt.eventually_ne hLead
  have hSample:∀ᶠu in 𝓝 t,E u↔∃y,RootGapSample (R u) B y∧a.holds (scalarGraphPoint u y):=by
    filter_upwards [hLeadNear,hBound] with u hu hb
    have hn:=bivariateAt_ne_zero_of_leading hu
    have hR:∀y∈R u,|y|<B:=by
      intro y hy
      exact hb y ((Polynomial.mem_roots hn).mp (Multiset.mem_toFinset.mp hy))
    have H:=actual_rootGapSample_exists (trueFiberExpr a (scalarPoint u)) (R u) B (actual_fiberCut_subset a u hn) hR
    simp only [trueFiberExpr_evaluation,scalarGraphPoint_concat] at H
    exact H
  have hOrder:=actual_local_rootBranch_order (T:=R t) (G:=G) (t:=t)
    (fun r hr=>⟨(hG r hr).1,(hG r hr).2.1.continuousAt⟩)
  have hCovR:∀ᶠu in 𝓝 t,∀y:ℝ,y∈R u↔∃r∈R t,y=G r u:=by
    filter_upwards [hLeadNear,hCov] with u hu H
    intro y
    exact (Multiset.mem_toFinset.trans (Polynomial.mem_roots (bivariateAt_ne_zero_of_leading hu))).trans (H y)
  have hRootSigns:∀ᶠu in 𝓝 t,∀r∈R t,
      (a.holds (scalarGraphPoint u (G r u))↔a.holds (scalarGraphPoint t r)):=by
    apply (eventually_all_finset _).mpr
    intro r hr
    have H:=a.eventually_holds_same_atoms (g:=fun u=>scalarGraphPoint u (G r u)) (t:=t) (by
      intro p hp
      simp only [←mvToBivariate_saEval,(hG r hr).1]
      exact (hG r hr).2.2 _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
    simpa only [(hG r hr).1] using H
  have hOutside (b:ℝ)(hb:|b|≥B):
      ∀ᶠu in 𝓝 t,a.holds (scalarGraphPoint u b)↔a.holds (scalarGraphPoint t b):=by
    apply actual_cutFree_curve_sign (g:=fun _=>b) a continuousAt_const
    intro hz
    exact (not_lt_of_ge hb) (hBound.self_of_nhds b hz)
  have hMid:∀ᶠu in 𝓝 t,∀l∈R t,∀r∈R t,AdjacentRealRoots (R t) l r→
    (a.holds (scalarGraphPoint u ((G l u+G r u)/2))↔a.holds (scalarGraphPoint t ((l+r)/2))):=by
    apply (eventually_all_finset _).mpr
    intro l hl
    apply (eventually_all_finset _).mpr
    intro r hr
    by_cases H:AdjacentRealRoots (R t) l r
    · have hNZ:bivariateEval P t ((l+r)/2)≠0:=by
        intro hz
        apply H.2.2.2 ((l+r)/2) ⟨by linarith [H.2.2.1],by linarith [H.2.2.1]⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (bivariateAt_ne_zero_of_leading hLead)).mpr hz)
      have hC:ContinuousAt (fun u=>(G l u+G r u)/2) t:=
        ((hG l hl).2.1.continuousAt.add (hG r hr).2.1.continuousAt).div_const _
      have hN:bivariateEval P t ((G l t+G r t)/2)≠0:=by
        rw [(hG l hl).1,(hG r hr).1];exact hNZ
      have hh:=actual_cutFree_curve_sign a hC hN
      exact hh.mono (fun u hu _=>by simpa only [(hG l hl).1,(hG r hr).1] using hu)
    · exact Filter.Eventually.of_forall (fun _ h=>False.elim (H h))
  have hp:=hOutside B (by simpa [abs_of_nonneg hB.le])
  have hm:=hOutside (-B) (by simpa [abs_neg,abs_of_nonneg hB.le])
  have hSampleT:=hSample.self_of_nhds
  filter_upwards [hSample,hOrder,hCovR,hRootSigns,hMid,hp,hm] with u hSU hO hC hRS hMS hPlus hMinus
  change E u↔E t
  rw [hSU,hSampleT]
  constructor
  · rintro ⟨y,hy,hTruth⟩
    rcases hy with hy|hy|hy|⟨l,r,hAdj,rfl⟩
    · obtain ⟨w,hw,rfl⟩:=(hC y).mp hy
      exact ⟨w,Or.inl hw,(hRS w hw).mp hTruth⟩
    · rw [hy] at hTruth
      exact ⟨B,Or.inr (Or.inl rfl),hPlus.mp hTruth⟩
    · rw [hy] at hTruth
      exact ⟨-B,Or.inr (Or.inr (Or.inl rfl)),hMinus.mp hTruth⟩
    · obtain ⟨v,hv,rfl⟩:=(hC l).mp hAdj.1
      obtain ⟨w,hw,rfl⟩:=(hC r).mp hAdj.2.1
      have H:AdjacentRealRoots (R t) v w:=(actual_adjacentRoot_transport hO hC hv hw).mp hAdj
      exact ⟨(v+w)/2,Or.inr (Or.inr (Or.inr ⟨v,w,H,rfl⟩)),(hMS v hv w hw H).mp hTruth⟩
  · rintro ⟨y,hy,hTruth⟩
    rcases hy with hy|hy|hy|⟨l,r,hAdj,rfl⟩
    · exact ⟨G y u,Or.inl ((hC _).mpr ⟨y,hy,rfl⟩),(hRS y hy).mpr hTruth⟩
    · rw [hy] at hTruth
      exact ⟨B,Or.inr (Or.inl rfl),hPlus.mpr hTruth⟩
    · rw [hy] at hTruth
      exact ⟨-B,Or.inr (Or.inr (Or.inl rfl)),hMinus.mpr hTruth⟩
    · have H:= (actual_adjacentRoot_transport hO hC hAdj.1 hAdj.2.1).mpr hAdj
      exact ⟨(G l u+G r u)/2,Or.inr (Or.inr (Or.inr ⟨_,_,H,rfl⟩)),(hMS l hAdj.1 r hAdj.2.1 hAdj).mpr hTruth⟩

end
end R604
