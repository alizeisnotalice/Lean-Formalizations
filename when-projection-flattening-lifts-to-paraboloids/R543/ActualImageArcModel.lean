module

public import R543.ActualHalfChartMeasure

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 10000000

theorem halfPiece_normal_mass {n k:ℕ}(hk:2≤ k)(γ:ℝ→EVec (n+1)){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(P:CurveHalfPiece γ a b k)
    (σ:Measure (EVec (n+1)))[IsProbabilityMeasure σ]
    {δ C:ℝ}(hδ:0< δ)(hC:0≤ C)
    (hBall:∀x:EVec (n+1),∀r>0,σ (ball x r)≤ ENNReal.ofReal (C*r^δ)):
    ∃Q≥ 1,∀θ:EVec (n+1),‖θ‖=1→∀v:ℝ,0< v→v≤ 1→
      halfPieceProjected P σ {s| |⟪θ,halfGraphTangent P.chart s⟫|< v}≤ ENNReal.ofReal (Q*v^(δ/((k-1:ℕ):ℝ))) :=by
  let μ:=halfPieceProjected P σ
  let τ:=halfPiecePullback P σ
  letI:IsFiniteMeasure μ:=by unfold μ halfPieceProjected;infer_instance
  letI:IsFiniteMeasure τ:=by unfold τ halfPiecePullback;infer_instance
  obtain ⟨L,hL,hLip⟩:=curveJet_lipschitz (j:=0) γ hγ (by omega)
  simp only [curveJet_zero] at hLip
  have hτ:τ (Icc a b)ᶜ=0:=by
    have hAE:=halfPiece_pullback_support P σ
    exact (hAE.mono fun x hx=>P.sub hx)
  obtain ⟨Q,hQ,hT⟩:=actual_normal_tangent_mass (by omega) hk γ hγ τ (halfPiece_pullback_mass P σ)
    hτ hδ (by positivity) (halfPiece_pullback_ball P σ hδ.le hL hLip hBall)
  obtain ⟨B,hB,hBd⟩:=curveJet_uniform_bound (j:=1) γ hγ (by omega)
  let α:=δ/((k-1:ℕ):ℝ)
  have hα:0< α:=div_pos hδ (by exact_mod_cast (show 0< k-1 by omega))
  have hB0:0< B:=zero_lt_one.trans_le hB
  refine ⟨max 1 Q*B^α,one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_rpow hB hα.le),?_⟩
  intro θ hθ v hv hv1
  have hSub:{s| |⟪θ,halfGraphTangent P.chart s⟫|< v}⊆
      halfInverse P.chart ⁻¹' {t| |⟪θ,clippedCurveJet γ a b 1 t⟫|≤ B*v} :=by
    intro s hs
    let t:=halfInverse P.chart s
    have ht:t∈Icc P.l P.r:=halfInverse_mem P.chart s
    have ht':t∈Icc a b:=P.sub ht
    change |⟪θ,clippedCurveJet γ a b 1 t⟫|≤ B*v
    rw [clippedCurveJet,clampReal_eq ht',halfPiece_tangent_eq P hγ (by omega) ht,real_inner_smul_right,abs_mul,
      abs_of_nonneg (halfWeight_nonneg P.chart ht)]
    exact mul_le_mul (halfPiece_weight_bound P hγ (by omega) hBd ht) (le_of_lt hs) (abs_nonneg _) hB0.le
  have hUpper: μ {s| |⟪θ,halfGraphTangent P.chart s⟫|< v}≤
      τ {t| |⟪θ,clippedCurveJet γ a b 1 t⟫|≤ B*v} :=by
    refine (measure_mono hSub).trans_eq ?_
    have hMeas:MeasurableSet {t| |⟪θ,clippedCurveJet γ a b 1 t⟫|≤ B*v}:=
      measurableSet_le (continuous_const.inner (clippedCurveJet_continuous γ hγ (by omega))).measurable.abs measurable_const
    exact (Measure.map_apply (halfInverse_continuous P.chart).measurable hMeas).symm
  change μ _≤_
  by_cases hSmall:B*v≤ 1
  · refine hUpper.trans ((hT θ hθ _ (mul_pos hB0 hv) hSmall).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    change Q*(B*v)^α≤ max 1 Q*B^α*v^α
    rw [Real.mul_rpow hB0.le hv.le,←mul_assoc Q]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hB0.le α)) (Real.rpow_nonneg hv.le α)
  · have hbig:1≤(B*v)^α:=Real.one_le_rpow (le_of_lt (lt_of_not_ge hSmall)) hα.le
    have hh:1≤ max 1 Q*B^α*v^α:=by
      rw [mul_assoc,←Real.mul_rpow hB0.le hv.le]
      exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hbig
    exact (measure_mono (subset_univ _)).trans ((halfPiece_projected_mass P σ).trans (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hh))

theorem imageArc_model {n k:ℕ}(hk:2≤ k)(γ:ℝ→EVec (n+1)){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(P:CurveHalfPiece γ a b k)
    (σ:Measure (EVec (n+1)))[IsProbabilityMeasure σ]
    {R:ℝ}(hR:1≤ R)(hσR:∀ᵐx∂σ,‖x‖ ≤ R)
    {D β dstar:ℝ}(hD:1< D)(hβ:0< β)(hβ1:β< 1)(hdstar:0< dstar)
    (hdiam:dstar≤ Metric.diam σ.support)(hUP:uniformlyPerfect σ D β):
    ∃X:CurveGroupModel (n+1) (k-1) (reverseExponent D β/((k-1:ℕ):ℝ)) (commonLineConstant D β) (commonLineExponent D β),
      X.μ.map X.g=σ.restrict (halfPieceArc P) :=by
  let A:=halfPieceArc P
  let μ:=halfPieceProjected P σ
  let ν:=arcExtension σ A P.chart.θ
  letI:IsFiniteMeasure μ:=by unfold μ halfPieceProjected;infer_instance
  let δ:=reverseExponent D β
  let r₀:=parameterCutoff dstar
  have hδ:0< δ:=reverseExponent_pos hD hβ hβ1
  have hr₀:0< r₀:=lt_min zero_lt_one (by positivity)
  have hcut:2*r₀≤ dstar/2:=by unfold r₀ parameterCutoff;linarith [min_le_right (1:ℝ) (dstar/4)]
  have hSep:=separated_of_support_diam σ hdstar hdiam
  have hAbs:=uniformlyPerfect_ball_all σ (show 0< dstar/2 by positivity) hr₀ hcut hD hβ hβ1 hUP hSep
  obtain ⟨Q,hQ,hT⟩:=halfPiece_normal_mass hk γ hγ P σ hδ (by positivity) hAbs
  let z:=γ P.l
  have hz:z∈A:=⟨P.l,left_mem_Icc.mpr P.chart.hab.le,rfl⟩
  let X:CurveGroupModel (n+1) (k-1) (δ/((k-1:ℕ):ℝ)) (commonLineConstant D β) (commonLineExponent D β) :=
    { a:=halfLeft P.chart
      b:=halfRight P.chart
      hab:=(halfInterval_nontrivial P.chart).le
      g:=halfGraph P.chart
      D:=halfGraphTangent P.chart
      gMeas:=(halfGraph_continuous P.chart).measurable
      DMeas:=(halfTangent_continuous P.chart).comp_continuous (halfInverse_continuous P.chart) (halfInverse_mem P.chart) |>.measurable
      C:=2
      K:=halfChordConstant P.chart
      Cpos:=by norm_num
      Kpos:=by unfold halfChordConstant;positivity
      Dbound:=fun t ht=>halfTangent_bound P.chart (halfInverse_mem P.chart t)
      chord:=halfGraph_chordControl P.chart (by have:=P.order;omega)
      μ:=μ
      ν:=ν
      μFinite:=inferInstance
      μMass:=halfPiece_projected_mass P σ
      μSupport:=halfPiece_projected_support P σ
      νProb:=inferInstance
      dom:=arcExtension_dominates σ (σ.restrict A) A P.chart.θ (halfPieceArc_compact P).measurableSet le_rfl
      Qt:=Q
      Qtpos:=hQ
      tangent:=hT
      r₀:=r₀
      r₀pos:=hr₀
      lineDecay:=arcExtension_line_decay σ A (halfPieceArc_compact P) (halfPieceArc_nonempty P) P.chart.θ P.chart.θunit
        (halfPieceArc_inverseLip P) hcut hD hβ hβ1 hUP hSep
      R:=2*R+‖z‖
      Rpos:=by positivity
      νBound:=arcExtension_ae_bounded σ A P.chart.θ z hz P.chart.θunit (zero_le_one.trans hR) hσR }
  exact ⟨X,halfPiece_projected_eq P σ⟩

end
end R543.Actual
