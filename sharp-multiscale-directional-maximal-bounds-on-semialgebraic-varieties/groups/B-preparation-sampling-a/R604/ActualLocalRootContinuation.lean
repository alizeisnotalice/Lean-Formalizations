module
public import R604.ActualLocalBivariateRootBound

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem bivariateAt_ne_zero_of_leading {p:RealBivariate}{t:ℝ}(h:p.leadingCoeff.eval t≠0):
    bivariateAt p t≠0:=by
  intro h0
  have hC:(bivariateAt p t).coeff p.natDegree=p.leadingCoeff.eval t:=by
    rw [bivariateAt,Polynomial.coeff_map,Polynomial.coeff_natDegree];rfl
  rw [←hC,h0] at h
  simp at h

/-- All real roots of a real polynomial with continuous bivariate
coefficients continue as a finite family of genuine analytic local
branches if the leading coefficient and all root derivatives are
nonzero. Compactness rules out the appearance of additional roots. -/
theorem actual_local_root_continuation (p:RealBivariate)(t:ℝ)
    (hLead:p.leadingCoeff.eval t≠0)
    (hSimple:∀y:ℝ,bivariateEval p t y=0→bivariateEval (bivariateDY p) t y≠0):
    let T:=(bivariateAt p t).roots.toFinset
    ∃G:ℝ→ℝ→ℝ,
      (∀y∈T,G y t=y∧AnalyticAt ℝ (G y) t)∧
      ∀ᶠu in 𝓝 t,∀y:ℝ,bivariateEval p u y=0↔∃r∈T,y=G r u:=by
  classical
  let T:=(bivariateAt p t).roots.toFinset
  have hp:=bivariateAt_ne_zero_of_leading hLead
  have hT:∀y:ℝ,y∈T↔bivariateEval p t y=0:=by
    intro y
    exact Multiset.mem_toFinset.trans (Polynomial.mem_roots hp)
  have H:∀y:ℝ,∃g:ℝ→ℝ,y∈T→g t=y∧AnalyticAt ℝ g t∧
      (∀ᶠu in 𝓝 t,bivariateEval p u (g u)=0)∧
      (∀ᶠz in 𝓝 (t,y),bivariateEval p z.1 z.2=0→z.2=g z.1):=by
    intro y
    by_cases hy:y∈T
    · have hr:=(hT y).mp hy
      obtain ⟨g,hg,ha,hbr,hun⟩:=actual_analytic_simple_root p t y hr (hSimple y hr)
      exact ⟨g,fun _=>⟨hg,ha,hbr,hun⟩⟩
    · exact ⟨fun _=>0,fun hy'=>False.elim (hy hy')⟩
  choose G HG using H
  obtain ⟨B,hB,hBound⟩:=actual_local_bivariate_root_bound p t hLead
  have hCover:∀ᶠu in 𝓝 t,∀y∈Icc (-B) B,
      bivariateEval p u y=0→∃r∈T,y=G r u:=by
    apply (isCompact_Icc.eventually_forall_of_forall_eventually)
    intro y _
    by_cases hy:y∈T
    · filter_upwards [(HG y hy).2.2.2] with z hz
      intro hr
      exact ⟨y,hy,hz hr⟩
    · have hn:bivariateEval p t y≠0:=fun hz=>hy ((hT y).mpr hz)
      filter_upwards [(bivariateEval_continuous p).continuousAt.eventually_ne hn] with z hz
      exact fun h=>False.elim (hz h)
  have hBranches:∀ᶠu in 𝓝 t,∀y∈T,bivariateEval p u (G y u)=0:=
    (eventually_all_finset T).mpr (fun y hy=>(HG y hy).2.2.1)
  refine ⟨G,fun y hy=>⟨(HG y hy).1,(HG y hy).2.1⟩,?_⟩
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
