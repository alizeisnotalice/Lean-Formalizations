module

public import R543.ActualAnalyticCurve
public import R543.ActualImageCurve

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Original analytic corollary with its actual finite-order conclusion
and both consequent flattening statements. No assumption of spanning. -/
theorem actual_analytic_curve_flattening (n:ℕ)(hd:2≤ n+1)(γ:ℝ→EVec (n+1)){a b:ℝ}{U:Set ℝ}
    (hab:a< b)(hU:IsOpen U)(hConn:IsPreconnected U)(hSub:Icc a b⊆U)
    (hγ:AnalyticOnNhd ℝ γ U)(hNotFlat:∀θ:EVec (n+1),‖θ‖=1→∀c:ℝ,∃t∈U,⟪θ,γ t⟫≠c):
    ∃k:ℕ,2≤ k ∧ finiteTypeCurve γ a b k ∧
    ∀D β ε:ℝ,1< D→0< β→β< 1→0< ε→
      ∃p:ℕ,0< p ∧ Even p ∧
        (∀σ:Measure (EVec (n+1)),IsProbabilityMeasure σ→σ.support⊆γ '' Icc a b→
          ∀dstar>0,dstar≤ Metric.diam σ.support→uniformlyPerfect σ D β→
          ∃C≥ 0,∀R≥ 1,ballFourierMoment σ p R≤ C*R^ε) ∧
        (∀μ:Measure ℝ,IsProbabilityMeasure μ→μ.support⊆Icc a b→
          ∀dstar>0,dstar≤ Metric.diam μ.support→uniformlyPerfect μ D β→
          ∃C≥ 0,∀R≥ 1,ballFourierMoment (μ.map γ) p R≤ C*R^ε) :=by
  obtain ⟨k,hk,hFT⟩:=actual_analytic_finite_type γ hab hU hConn hSub hγ hNotFlat
  refine ⟨k,hk,hFT,?_⟩
  intro D β ε hD hβ hβ1 hε
  -- the same model exponent can be used for both by taking their sum
  obtain ⟨p,hp,hpe,hImg⟩:=actual_finite_type_image_flattening n k hd hk hD hβ hβ1 hε
  obtain ⟨q,hq,hqe,hParam⟩:=actual_finite_type_parameter_flattening n k hk hD hβ hβ1 hε
  have hLift (σ:Measure (EVec (n+1)))[IsProbabilityMeasure σ](p q:ℕ)(hle:p≤ q)(R:ℝ)(hR:1≤ R):
      ballFourierMoment σ q R≤ ballFourierMoment σ p R:=by
    let ω:Measure (EVec (n+1)):=volume.restrict (closedBall 0 R)
    letI:IsFiniteMeasure ω:=⟨by unfold ω;rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact measure_closedBall_lt_top⟩
    apply integral_mono (fourierMoment_integrable ω σ q) (fourierMoment_integrable ω σ p)
    intro ξ
    exact pow_le_pow_of_le_one (norm_nonneg _) ((norm_charFun_le _).trans_eq (by simp)) hle

  refine ⟨p+q,by omega,hpe.add hqe,?_,?_⟩
  · intro σ hProb hSupport dstar hdstar hdiam hUP
    letI:=hProb
    have hS:σ.support⊆⋃i:Fin 1,(fun _=>γ) i '' Icc ((fun _=>a) i) ((fun _=>b) i):=fun x hx=>mem_iUnion.mpr ⟨0,hSupport hx⟩
    obtain ⟨C,hC,h⟩:=hImg 1 (fun _=>γ) (fun _=>a) (fun _=>b) (fun _=>hFT) σ hProb hS dstar hdstar hdiam hUP
    exact ⟨C,hC,fun R hR=>(hLift σ p (p+q) (by omega) R hR).trans (h R hR)⟩
  · intro μ hProb hSupport dstar hdstar hdiam hUP
    letI:=hProb
    obtain ⟨C,hC,h⟩:=hParam γ a b hFT μ hProb hSupport dstar hdstar hdiam hUP
    let g:=clippedCurveJet γ a b 0
    have hMap:μ.map γ=μ.map g:=by
      apply Measure.map_congr
      have hAE:∀ᵐx∂μ,x∈Icc a b:=measure_mono_null (compl_subset_compl.mpr hSupport) Measure.measure_compl_support
      filter_upwards [hAE] with x hx
      simp [g,clippedCurveJet,curveJet_zero,clampReal_eq hx]
    rw [hMap] at h ⊢
    letI:IsProbabilityMeasure (μ.map g):=by
      refine ⟨?_⟩
      rw [Measure.map_apply (clippedCurveJet_continuous γ hFT (by omega :0≤k)).measurable MeasurableSet.univ,preimage_univ,measure_univ]
    exact ⟨C,hC,fun R hR=>(hLift _ q (p+q) (by omega) R hR).trans (h R hR)⟩

end
end R543.Actual
