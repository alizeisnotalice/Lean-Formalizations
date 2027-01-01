module
public import R604.ActualBivariateFactorSelection

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

/-- The finite algebraic branch selector is constant on any
connected set avoiding the exact projection cut. No quantifier
elimination or root-selection theorem is assumed. -/
theorem actual_bivariate_branch_fixed {p:RealBivariate}{M:ℕ}(hp:p≠0)(hD:bivariateDegreeLE p M):
    ∃T:Finset ℝ,T.card≤(2*M)*M+(2*M)^2*(2*M^2)∧
    ∀S:Set ℝ,IsPreconnected S→S.Nonempty→(∀t∈S,t∉T)→
    ∀g:ℝ→ℝ,ContinuousOn g S→(∀t∈S,bivariateEval p t (g t)=0)→
    ∃q∈bivariateFactors p,0<q.natDegree∧(∀t∈S,bivariateEval q t (g t)=0):=by
  obtain ⟨T,hT,hVert,hPair⟩:=actual_bivariate_factor_selection_cut hp hD
  refine ⟨T,hT,?_⟩
  intro S hConn hNE hNo g hg hRoot
  letI:PreconnectedSpace S:=Subtype.preconnectedSpace hConn
  obtain ⟨t₀,ht₀⟩:=hNE
  obtain ⟨q,hq,hq0⟩:=bivariateFactors_root hp (hRoot t₀ ht₀)
  have hDeg:0<q.natDegree:=by
    by_contra! h
    exact hNo t₀ ht₀ (hVert q hq t₀ (g t₀) (by omega) hq0)
  let U:RealBivariate→S→ℝ:=fun r t=>bivariateEval r t.val (g t.val)
  have hU:∀r,Continuous (U r):=by
    intro r
    exact (bivariateEval_continuous r).comp (continuous_subtype_val.prodMk (continuousOn_iff_continuous_restrict.mp hg))
  let A:Set S:={t|U q t=0}
  have hClosed:IsClosed A:=isClosed_eq (hU q) continuous_const
  have hOpen:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hAll:∀r∈(bivariateFactors p).filter (fun r=>r≠q),U r t≠0:=by
      intro r hr hz
      have H:=Finset.mem_filter.mp hr
      exact hNo t.val t.property (hPair q hq r H.1 H.2.symm hDeg t.val (g t.val) ht hz)
    have hN:∀ᶠ s in 𝓝 t,∀r∈(bivariateFactors p).filter (fun r=>r≠q),U r s≠0:=
      (eventually_all_finset ((bivariateFactors p).filter (fun r=>r≠q))).mpr
        (fun r hr=>(hU r).continuousAt.eventually_ne (hAll r hr))
    apply hN.mono
    intro s hs
    obtain ⟨r,hr,hz⟩:=bivariateFactors_root hp (hRoot s.val s.property)
    have he:r=q:=by
      by_contra h
      exact hs r (Finset.mem_filter.mpr ⟨hr,h⟩) hz
    simpa [A,U,he] using hz
  have hA:A.Nonempty:=⟨⟨t₀,ht₀⟩,hq0⟩
  have hAll:IsClopen A:=⟨hClosed,hOpen⟩
  have hEq:=hAll.eq_univ hA
  refine ⟨q,hq,hDeg,fun t ht=>?_⟩
  have H:(⟨t,ht⟩:S)∈A:=by rw [hEq];exact mem_univ _
  exact H

end
end R604
