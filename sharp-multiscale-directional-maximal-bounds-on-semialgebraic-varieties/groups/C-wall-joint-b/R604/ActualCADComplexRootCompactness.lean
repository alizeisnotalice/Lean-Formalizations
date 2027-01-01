module
public import R604.ActualCADComplexRootRoster

@[expose] public section
namespace R604
open Polynomial Filter Set NNReal
open scoped Classical Topology
noncomputable section

theorem cauchyBound_eventually_bounded {d:ℕ}(p:ℂ[X])(P:ℕ→ℂ[X])
    (hp:p≠0)(hd:p.natDegree=d)(hD:∀n,(P n).natDegree=d)
    (hc:∀k,Tendsto (fun n=>(P n).coeff k) atTop (𝓝 (p.coeff k))):
    ∃B:ℝ≥0,∀ᶠn in atTop,(P n).cauchyBound≤B:=by
  let B:ℝ≥0:=(Finset.range d).sup (fun k=>‖p.coeff k‖₊)+1
  let b:ℝ≥0:=‖p.leadingCoeff‖₊/2
  have hb:0<b:=by
    dsimp [b]
    apply div_pos
    · exact pos_iff_ne_zero.mpr (nnnorm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp))
    · norm_num
  have hcB:∀ᶠn in atTop,∀k∈Finset.range d,‖(P n).coeff k‖₊≤B:=by
    apply (Filter.eventually_all_finset _).2
    intro k hk
    have H:=Finset.le_sup (f:=fun k=>‖p.coeff k‖₊) hk
    have hLT:‖p.coeff k‖₊<B:=by
      exact H.trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact (hc k).nnNorm.eventually_le_const hLT
  have hcl:Tendsto (fun n=>‖(P n).leadingCoeff‖₊) atTop (𝓝 ‖p.leadingCoeff‖₊):=by
    simpa only [←Polynomial.coeff_natDegree,hD,hd] using (hc d).nnNorm
  have hbLT:b<‖p.leadingCoeff‖₊:=by
    dsimp [b]
    exact div_lt_self (by simpa using (Polynomial.leadingCoeff_ne_zero.mpr hp)) (by norm_num)
  have hcb:=hcl.eventually_const_le hbLT
  refine ⟨B/b+1,?_⟩
  filter_upwards [hcB,hcb] with n H1 H2
  have HB:∀k<(P n).natDegree,‖(P n).coeff k‖₊≤B:=by
    intro k hk
    apply H1 k
    exact Finset.mem_range.mpr (hD n ▸ hk)
  apply (Polynomial.cauchyBound_le HB).trans
  gcongr

/-- Every coefficient-convergent fixed-degree sequence admits nearby
root-vector matchings with its nonzero limit polynomial. This statement
makes no simplicity or genericity assumption on roots. -/
theorem complexRootRoster_eventually_close {d:ℕ}(p:ℂ[X])(P:ℕ→ℂ[X])
    (hp:p≠0)(hpP:∀n,P n≠0)(hd:p.natDegree=d)(hD:∀n,(P n).natDegree=d)
    (hc:∀k,Tendsto (fun n=>(P n).coeff k) atTop (𝓝 (p.coeff k)))
    (ε:ℝ)(hε:0<ε):
    ∀ᶠn in atTop,∃u v:Fin d→ℂ,ComplexRootRoster p u∧ComplexRootRoster (P n) v∧
      ∀ i,dist (u i) (v i)<ε:=by
  by_contra! H
  obtain ⟨φ,hφ,hBad⟩:=Filter.extraction_of_frequently_atTop H
  let Q:=P∘φ
  have hQ:∀n,(Q n).natDegree=d:=fun n=>hD _
  have hcQ:∀k,Tendsto (fun n=>(Q n).coeff k) atTop (𝓝 (p.coeff k)):=
    fun k=>(hc k).comp hφ.tendsto_atTop
  choose v hv using fun n=>complexRootRoster_exists (Q n) d (hQ n)
  obtain ⟨B,hB⟩:=cauchyBound_eventually_bounded p Q hp hd hQ hcQ
  let K:Set (Fin d→ℂ):=Set.pi Set.univ (fun _=>Metric.closedBall 0 (B:ℝ))
  have hK:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_closedBall _ _)
  have hVK:∀ᶠn in atTop,v n∈K:=by
    filter_upwards [hB] with n hn
    intro i _
    have Hr:=complexRootRoster_isRoot (hv n) i
    have Hd:=Hr.norm_lt_cauchyBound (hpP (φ n))
    have Hn:‖v n i‖₊≤B:=Hd.le.trans hn
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right];exact NNReal.coe_le_coe.mpr Hn)
  obtain ⟨u,huK,ψ,hψ,hu⟩:=hK.tendsto_subseq' hVK.frequently
  have hub:ComplexRootRoster p u:=complexRootRoster_limit p (Q∘ψ) hd
    (fun n=>hQ _) (fun k=>(hcQ k).comp hψ.tendsto_atTop) (v∘ψ)
    (fun n=>hv _) u hu
  have hclose:∀ᶠn in atTop,∀i, dist (u i) (v (ψ n) i)<ε:=by
    rw [Filter.eventually_all]
    intro i
    have Hi:=tendsto_pi_nhds.mp hu i
    have hh:∀ᶠn in atTop,dist ((v ∘ ψ) n i) (u i)<ε:=
      Metric.tendsto_nhds.mp Hi ε hε
    simpa only [Function.comp_apply,dist_comm] using hh
  obtain ⟨n,hn⟩:=hclose.exists
  obtain ⟨i,hi⟩:=hBad (ψ n) u (v (ψ n)) hub (hv (ψ n))
  exact (not_lt_of_ge hi) (hn i)

end
end R604
