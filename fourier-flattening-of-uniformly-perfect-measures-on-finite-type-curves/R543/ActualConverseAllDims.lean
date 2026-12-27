module

public import R543.ActualOneDimensional
public import R543.ActualCurveConverse

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- The planar/higher-dimensional converse and its one-dimensional
degenerate dimensional case, with the same original smooth motion assumption. -/
theorem actual_smooth_curve_flattening_iff_all_dims (n:ℕ)(γ:ℝ→ EVec (n+1)){a b:ℝ}
    (hab:a< b)(hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))
    (hMotion:∀t∈Icc a b,∃j:ℕ,curveJet γ a b (j+1) t≠0):
    actualUniversalImageFlattening γ a b ↔
      ∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t))=⊤ :=by
  cases n with
  | succ n=>exact actual_smooth_curve_flattening_iff (n+1) (by omega) γ hab hγ hMotion
  | zero=>
    have hSpan:∀t∈Icc a b,Submodule.span ℝ (Set.range (fun j:ℕ=>curveJet γ a b (j+1) t))=⊤:=by
      intro t ht
      obtain ⟨j,hj⟩:=hMotion t ht
      apply top_le_iff.mp
      rw [←oneDim_span hj]
      exact Submodule.span_mono (singleton_subset_iff.mpr (mem_range_self j))
    have hFlat:actualUniversalImageFlattening γ a b:=by
      intro σ hσ hSupport hdiam D β hD hβ hβ1 hUP ε hε
      letI:=hσ
      obtain ⟨z,hz,hMax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) (hγ 0).continuousOn.norm
      let M:=⌈‖γ z‖⌉₊
      have hSupp:∀ᵐx∂σ,‖x‖≤(M:ℝ):=by
        have hAE:∀ᵐx∂σ,x∈γ '' Icc a b:=measure_mono_null (compl_subset_compl.mpr hSupport) Measure.measure_compl_support
        filter_upwards [hAE] with x hx
        obtain ⟨t,ht,rfl⟩:=hx
        exact (hMax ht).trans (Nat.le_ceil _)
      obtain ⟨p,hp,hpe,C,hC,hU⟩:=actual_oneDim_UP_flattening σ hD hβ hβ1 hdiam le_rfl hUP hSupp hε
      refine ⟨(p:ℝ),by exact_mod_cast hp,C,hC,?_⟩
      intro R hR
      unfold realBallFourierMoment
      simp_rw [Real.rpow_natCast]
      exact hU R hR
    exact ⟨fun _=>hSpan,fun _=>hFlat⟩

/-- The equivalent common-order formulation of the smooth-curve theorem. -/
theorem actual_smooth_curve_common_order_iff (n:ℕ)(γ:ℝ→ EVec (n+1)){a b:ℝ}
    (hab:a< b)(hγ:∀j:ℕ,ContDiffOn ℝ j γ (Icc a b))
    (hMotion:∀t∈Icc a b,∃j:ℕ,curveJet γ a b (j+1) t≠0):
    actualUniversalImageFlattening γ a b ↔ ∃k:ℕ,2≤ k ∧ finiteTypeCurve γ a b k :=by
  rw [actual_smooth_curve_flattening_iff_all_dims n γ hab hγ hMotion]
  exact ⟨smooth_allJets_finiteType γ hab hγ,fun ⟨k,hk,hFT⟩=>finiteType_allJets γ hFT⟩

end
end R543.Actual
