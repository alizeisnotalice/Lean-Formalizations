module

public import R543.ActualAllJetCompact
public import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem analytic_project_jet {d:ℕ}(γ:ℝ→EVec d){U:Set ℝ}(hU:IsOpen U)
    (hγ:AnalyticOnNhd ℝ γ U)(θ:EVec d)(j:ℕ):
    EqOn (iteratedDeriv j (fun t=>⟪θ,γ t⟫)) (fun t=>⟪θ,iteratedDeriv j γ t⟫) U :=by
  have ha (j:ℕ):AnalyticOnNhd ℝ (iteratedDeriv j γ) U:=by
    induction j with
    | zero=>simpa only [iteratedDeriv_zero] using hγ
    | succ j ih=>rw [iteratedDeriv_succ];exact ih.deriv
  induction j with
  | zero=>simp only [iteratedDeriv_zero];exact Set.eqOn_refl _ _
  | succ j ih=>
    intro t ht
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    have he:iteratedDeriv j (fun t=>⟪θ,γ t⟫) =ᶠ[𝓝 t] (fun t=>⟪θ,iteratedDeriv j γ t⟫):=
      Filter.mem_of_superset (hU.mem_nhds ht) ih
    rw [he.deriv_eq]
    simpa using ((hasDerivAt_const t θ).inner ℝ ((ha j t ht).differentiableAt.hasDerivAt)).deriv

theorem analytic_flat_zero {f:ℝ→ℝ}{t:ℝ}(hf:AnalyticAt ℝ f t)
    (h:∀j:ℕ,iteratedDeriv j f t=0):
    f=ᶠ[𝓝 t] (fun _=>0) :=by
  apply analyticOrderAt_eq_top.mp
  by_contra hn
  let n:ℕ:=(analyticOrderAt f t).toNat
  have hN:(n:ℕ∞)=analyticOrderAt f t:=ENat.natCast_toNat hn
  have hle:((n+1:ℕ):ℕ∞)≤ analyticOrderAt f t:=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr (fun i _=>h i)
  rw [←hN,ENat.natCast_le_natCast] at hle
  omega

/-- Literal real analytic continuation and compactness yield uniform
finite type on the closed interval, with the actual one-sided jets. -/
theorem actual_analytic_finite_type {d:ℕ}(γ:ℝ→EVec d){a b:ℝ}{U:Set ℝ}
    (hab:a< b)(hU:IsOpen U)(hConn:IsPreconnected U)(hSub:Icc a b⊆U)
    (hγ:AnalyticOnNhd ℝ γ U)
    (hNotFlat:∀θ:EVec d,‖θ‖=1→∀c:ℝ,∃t∈U,⟪θ,γ t⟫≠c):
    ∃k:ℕ,2≤ k ∧ finiteTypeCurve γ a b k :=by
  have hSmooth (j:ℕ):ContDiffOn ℝ j γ (Icc a b):=
    (hγ.contDiffOn (n:=j) hU.uniqueDiffOn).mono hSub
  apply smooth_allJets_finiteType γ hab hSmooth
  intro t ht
  apply allNormals_span
  intro θ hθ
  by_contra! H
  let g (s:ℝ):ℝ:=⟪θ,γ s⟫
  let f (s:ℝ):ℝ:=g s-g t
  have hg:AnalyticOnNhd ℝ g U:=by
    intro s hs
    have hc:AnalyticAt ℝ (innerSL ℝ θ) (γ s):=(innerSL ℝ θ).analyticAt _
    exact hc.comp (hγ s hs)
  have hf:AnalyticOnNhd ℝ f U:=by
    intro s hs
    exact (hg s hs).sub analyticAt_const
  have hZ (j:ℕ):iteratedDeriv j f t=0:=by
    cases j with
    | zero=>simp [f,iteratedDeriv_zero]
    | succ j=>
      unfold f
      rw [iteratedDeriv_fun_sub (hg t (hSub ht)).contDiffAt (contDiffAt_const),iteratedDeriv_const]
      simp only [Nat.succ_ne_zero,if_false,sub_zero]
      have hh:=analytic_project_jet γ hU hγ θ (j+1) (hSub ht)
      change iteratedDeriv (j+1) g t=⟪θ,iteratedDeriv (j+1) γ t⟫ at hh
      rw [hh]
      have he:curveJet γ a b (j+1) t=iteratedDeriv (j+1) γ t:=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) (hγ t (hSub ht)).contDiffAt ht
      rw [←he]
      exact H j
  have hloc:=analytic_flat_zero (hf t (hSub ht)) hZ
  have hglob:=hf.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) hConn (hSub ht) hloc
  obtain ⟨s,hs,hcontra⟩:=hNotFlat θ hθ (g t)
  exact hcontra (sub_eq_zero.mp (hglob hs))

end
end R543.Actual
