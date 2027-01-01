module
public import R604.ActualRootRankTransport

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def bivariateRealRoots (P:RealBivariate)(t:ℝ):Finset ℝ:=(bivariateAt P t).roots.toFinset

def bivariateRankGraph (a:SAExpr 2)(P:RealBivariate)(k:ℕ)(t:ℝ):Prop:=
  ∃r∈bivariateRealRoots P t,realRootRank (bivariateRealRoots P t) r=k∧a.holds (scalarGraphPoint t r)

def bivariateRankFunction (P:RealBivariate)(k:ℕ)(t:ℝ):ℝ:=
  rankedRootValue (bivariateRealRoots P t) k

theorem actual_rankedRoot_local (a:SAExpr 2){P:RealBivariate}{M D:ℕ}
    (hP:P≠0)(hDP:bivariateDegreeLE P M)
    (hS:a.size≤D)(hD:∀p∈a.atoms,bivariateDegreeLE (mvToBivariate p) M):
    ∃T:Finset ℝ,T.card≤factorRootContinuationBudget M D∧
      (∀t:ℝ,t∉T→∀y:ℝ,bivariateEval P t y=0↔y∈bivariateRealRoots P t)∧
      ∀k:ℕ,∀t:ℝ,t∉T→
        (∀ᶠu in 𝓝 t,bivariateRankGraph a P k u↔bivariateRankGraph a P k t)∧
        (bivariateRankGraph a P k t→AnalyticAt ℝ (bivariateRankFunction P k) t):=by
  classical
  let A:=a.atoms.image mvToBivariate
  have hA:A.card≤D:=Finset.card_image_le.trans (a.atoms_card.trans hS)
  obtain ⟨T,hT,HT⟩:=actual_factor_root_continuation_cut hP hDP A hA (by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact hD q hq)
  refine ⟨T,hT,?_,?_⟩
  · intro t ht y
    exact ((Multiset.mem_toFinset.trans (Polynomial.mem_roots (bivariateAt_ne_zero_of_leading (HT t ht).1)))).symm
  intro k t ht
  obtain ⟨hLead,G,hG,hCov⟩:=HT t ht
  let R:=bivariateRealRoots P
  have hLeadNear:∀ᶠu in 𝓝 t,P.leadingCoeff.eval u≠0:=
    P.leadingCoeff.continuous.continuousAt.eventually_ne hLead
  have hOrder:=actual_local_rootBranch_order (T:=R t) (G:=G) (t:=t)
    (fun r hr=>⟨(hG r hr).1,(hG r hr).2.1.continuousAt⟩)
  have hCovR:∀ᶠu in 𝓝 t,∀y:ℝ,y∈R u↔∃r∈R t,y=G r u:=by
    filter_upwards [hLeadNear,hCov] with u hu H
    intro y
    exact (Multiset.mem_toFinset.trans (Polynomial.mem_roots (bivariateAt_ne_zero_of_leading hu))).trans (H y)
  have hRank:∀ᶠu in 𝓝 t,∀r∈R t,realRootRank (R u) (G r u)=realRootRank (R t) r:=by
    filter_upwards [hOrder,hCovR] with u ho hc
    intro r hr
    exact realRootRank_transport ho hc hr
  have hRootSigns:∀ᶠu in 𝓝 t,∀r∈R t,
      (a.holds (scalarGraphPoint u (G r u))↔a.holds (scalarGraphPoint t r)):=by
    apply (eventually_all_finset _).mpr
    intro r hr
    have H:=a.eventually_holds_same_atoms (g:=fun u=>scalarGraphPoint u (G r u)) (t:=t) (by
      intro p hp
      simp only [←mvToBivariate_saEval,(hG r hr).1]
      exact (hG r hr).2.2 _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩))
    simpa only [(hG r hr).1] using H
  constructor
  · filter_upwards [hRank,hCovR,hRootSigns] with u hr hc hs
    constructor
    · rintro ⟨y,hy,hyRank,hyHold⟩
      obtain ⟨r,hr',rfl⟩:=(hc y).mp hy
      exact ⟨r,hr',(hr r hr').symm.trans hyRank,(hs r hr').mp hyHold⟩
    · rintro ⟨r,hr',hrRank,hrHold⟩
      exact ⟨G r u,(hc _).mpr ⟨r,hr',rfl⟩,(hr r hr').trans hrRank,(hs r hr').mpr hrHold⟩
  · rintro ⟨r,hr,hrRank,hrHold⟩
    apply (hG r hr).2.1.congr
    filter_upwards [hRank,hCovR] with u H C
    exact (rankedRootValue_eq ((C _).mpr ⟨r,hr,rfl⟩) ((H r hr).trans hrRank)).symm

end
end R604
