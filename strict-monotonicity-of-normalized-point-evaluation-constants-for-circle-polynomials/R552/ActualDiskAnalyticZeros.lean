module
public import R552.ActualDiskExtendedTransform
public import Mathlib.Analysis.Meromorphic.FactorizedRational
public import Mathlib.Analysis.Complex.BranchLogRoot
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial Function
open scoped ENNReal ComplexConjugate BigOperators

/-- Complete zero divisor, including boundary multiplicities. This decomposition
uses actual analytic order and Mathlib's local rational extraction, not an
assumed argument principle or an abstract root count. -/
theorem actual_analytic_disk_zeros {f:ℂ→ℂ}{R:ℝ}(hR:0<R)(hf:AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hn:∃ z∈Metric.closedBall (0:ℂ) R,f z≠0):
    ∃ S:Finset ℂ,∃ m:ℂ→ℕ,∃ g:ℂ→ℂ,
      (∀z∈S,z∈Metric.closedBall 0 R ∧ 0<m z) ∧
      (∀z∈Metric.closedBall 0 R,analyticOrderAt f z=(m z:ℕ∞)) ∧
      (∀z,z∉S→m z=0) ∧ AnalyticOnNhd ℂ g (Metric.closedBall 0 R) ∧
      (∀z∈Metric.closedBall 0 R,g z≠0) ∧
      EqOn f (fun z=>g z*∏ u∈S,(z-u)^m u) (Metric.closedBall 0 R):=by
  classical
  let U:=Metric.closedBall (0:ℂ) R
  let d:=MeromorphicOn.divisor f U
  have hPre:IsPreconnected U:=(convex_closedBall (0:ℂ) R).isPreconnected
  obtain ⟨z₀,hz₀,hf₀⟩:=hn
  have hOrd (z:ℂ)(hz:z∈U):analyticOrderAt f z≠⊤:=hf.analyticOrderAt_ne_top_of_isPreconnected hPre hz₀ hz
    (by rw [(hf z₀ hz₀).analyticOrderAt_eq_zero.mpr hf₀];exact ENat.zero_ne_top)
  have hFin: (Function.support d).Finite := d.finiteSupport (isCompact_closedBall _ _)
  have hd0 (z:ℂ):0≤d z:=MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf z
  let S:=hFin.toFinset
  let m (z:ℂ):ℕ:=(d z).toNat
  have hOrder (z:ℂ)(hz:z∈U):analyticOrderAt f z=(m z:ℕ∞):=by
    obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp (hOrd z hz)
    have hd:d z=(k:ℤ):=by
      unfold d
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz,←hk]
      rfl
    rw [←hk]
    simp[m,hd]
  have hS (z:ℂ)(hz:z∈S):z∈U ∧ 0<m z:=by
    have hs: z∈Function.support d:=hFin.mem_toFinset.mp hz
    have hpos:0<d z:=lt_of_le_of_ne (hd0 z) (Ne.symm hs)
    exact ⟨d.supportWithinDomain hs,by dsimp[m];omega⟩
  have hOutside (z:ℂ)(hz:z∉S):m z=0:=by
    have hd:d z=0:=by by_contra! h;exact hz (hFin.mem_toFinset.mpr h)
    simp [m,hd]
  obtain ⟨g,hg,hgn,hEq⟩:=hf.meromorphicOn.extract_zeros_poles
    (fun z=>by rw [(hf z z.property).meromorphicOrderAt_eq]; exact fun h=>(hOrd z z.property) (by simpa using h)) hFin
  have hFac:Function.factorizedRational d=(fun z:ℂ=>∏ u∈S,(z-u)^m u):=by
    funext z
    rw [Function.FactorizedRational.finprod_eq_fun hFin]
    simp only [Function.comp_apply]
    rw [finprod_eq_prod_of_mulSupport_subset (s:=S)]
    · apply Finset.prod_congr rfl
      intro u hu
      rw [←Int.toNat_of_nonneg (hd0 u),zpow_natCast]
    · intro u hu
      by_contra! hh
      have he:d u=0:=by by_contra! h;exact hh (hFin.mem_toFinset.mpr h)
      exact hu (by simp [he])
  let F (z:ℂ):ℂ:=g z*∏ u∈S,(z-u)^m u
  have hF:AnalyticOnNhd ℂ F U:=by
    intro z hz
    unfold F
    apply (hg z hz).mul
    exact Finset.analyticAt_fun_prod S fun u hu=>(analyticAt_id.sub analyticAt_const).pow _
  have hEq':f=ᶠ[codiscreteWithin U] F:=by
    rw [hFac] at hEq
    exact hEq.mono fun z he=>by simpa [F,smul_eq_mul,mul_comm] using he
  have h0:(0:ℂ)∈U:=by simp [U,hR.le]
  have hE:=eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hEq' 0 h0
  have hU:∀ᶠ z in 𝓝[≠] (0:ℂ),z∈U:=eventually_nhdsWithin_of_eventually_nhds
    (Metric.closedBall_mem_nhds _ hR)
  have hEq'' : f=ᶠ[𝓝[≠] (0:ℂ)] F:=by filter_upwards [hE,hU] with z h hz; exact h hz
  refine ⟨S,m,g,hS,hOrder,hOutside,hg,fun z hz=>hgn ⟨z,hz⟩,?_⟩
  exact hf.eqOn_of_preconnected_of_frequently_eq hF hPre h0 hEq''.frequently

end R552
