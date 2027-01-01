module
public import R604.ActualLocalRootContinuationFromBranches

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem actual_local_root_continuation_with_property (p:RealBivariate)(t:ℝ)
    (hLead:p.leadingCoeff.eval t≠0)(Extra:ℝ→(ℝ→ℝ)→Prop)
    (hBranch:∀y:ℝ,bivariateEval p t y=0→
      ∃g:ℝ→ℝ,g t=y∧AnalyticAt ℝ g t∧Extra y g∧
      (∀ᶠu in 𝓝 t,bivariateEval p u (g u)=0)∧
      (∀ᶠz in 𝓝 (t,y),bivariateEval p z.1 z.2=0→z.2=g z.1)):
    let T:=(bivariateAt p t).roots.toFinset
    ∃G:ℝ→ℝ→ℝ,
      (∀y∈T,G y t=y∧AnalyticAt ℝ (G y) t∧Extra y (G y))∧
      ∀ᶠu in 𝓝 t,∀y:ℝ,bivariateEval p u y=0↔∃r∈T,y=G r u:=by
  classical
  let T:=(bivariateAt p t).roots.toFinset
  have hp:=bivariateAt_ne_zero_of_leading hLead
  have hT:∀y:ℝ,y∈T↔bivariateEval p t y=0:=by
    intro y
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots hp)
  have H:∀y:ℝ,∃g:ℝ→ℝ,y∈T→g t=y∧AnalyticAt ℝ g t∧Extra y g∧
      (∀ᶠu in 𝓝 t,bivariateEval p u (g u)=0)∧
      (∀ᶠz in 𝓝 (t,y),bivariateEval p z.1 z.2=0→z.2=g z.1):=by
    intro y
    by_cases hy:y∈T
    · have hr:=(hT y).mp hy
      obtain ⟨g,hg,ha,hExtra,hbr,hun⟩:=hBranch y hr
      exact ⟨g,fun _=>⟨hg,ha,hExtra,hbr,hun⟩⟩
    · exact ⟨fun _=>0,fun hy'=>False.elim (hy hy')⟩
  choose G HG using H
  obtain ⟨B,hB,hBound⟩:=actual_local_bivariate_root_bound p t hLead
  have hCover:∀ᶠu in 𝓝 t,∀y∈Icc (-B) B,
      bivariateEval p u y=0→∃r∈T,y=G r u:=by
    apply (isCompact_Icc.eventually_forall_of_forall_eventually)
    intro y _
    by_cases hy:y∈T
    · filter_upwards [(HG y hy).2.2.2.2] with z hz
      intro hr
      exact ⟨y,hy,hz hr⟩
    · have hn:bivariateEval p t y≠0:=fun hz=>hy ((hT y).mpr hz)
      filter_upwards [(bivariateEval_continuous p).continuousAt.eventually_ne hn] with z hz
      exact fun h=>False.elim (hz h)
  have hBranches:∀ᶠu in 𝓝 t,∀y∈T,bivariateEval p u (G y u)=0:=
    (eventually_all_finset T).mpr (fun y hy=>(HG y hy).2.2.2.1)
  refine ⟨G,fun y hy=>⟨(HG y hy).1,(HG y hy).2.1,(HG y hy).2.2.1⟩,?_⟩
  filter_upwards [hBound,hCover,hBranches] with u hu hc hb
  intro y
  constructor
  · intro hy
    have h:=abs_lt.mp (hu y hy)
    exact hc y ⟨h.1.le,h.2.le⟩ hy
  · rintro ⟨r,hr,rfl⟩
    exact hb r hr


end
end R604
