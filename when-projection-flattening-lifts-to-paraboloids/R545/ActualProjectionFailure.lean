module
public import R545.ActualFejerLimsup

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

/-- The literal open-ball flattening property of the manuscript. -/
def actualOpenFlattening {d:ℕ}(σ:Measure (EVec d)):Prop:=
  ∀ε:ℝ,0<ε→∃p:ℝ,1≤p ∧ ∃C:ℝ,0≤C ∧ ∀R:ℝ,1≤R→actualOpenRealMoment σ p R≤C*R^ε

theorem actualOpenRealMoment_nonneg {d:ℕ}(σ:Measure (EVec d))(p R:ℝ):
    0≤actualOpenRealMoment σ p R:=integral_nonneg fun ξ=>Real.rpow_nonneg (norm_nonneg _) _

theorem actual_positive_log_growth_not_flattening {d:ℕ}(σ:Measure (EVec d))
    {b:ℝ}(hb:0<b)
    (h:∀p:ℝ,0<p→(b:EReal)≤limsup (fun R:ℝ=>((Real.log (actualOpenRealMoment σ p R)/Real.log R:ℝ):EReal)) atTop):
    ¬actualOpenFlattening σ:=by
  intro hFlat
  obtain ⟨p,hp,C,hC,HC⟩:=hFlat (b/2) (by positivity)
  let D:=max 1 C
  have hD:0<D:=zero_lt_one.trans_le (le_max_left _ _)
  have hLogD:0≤Real.log D:=Real.log_nonneg (le_max_left _ _)
  have hApprox:∀ᶠR:ℝ in atTop,((Real.log (actualOpenRealMoment σ p R)/Real.log R:ℝ):EReal)≤(3*b/4:ℝ):=by
    filter_upwards[eventually_ge_atTop 2,(tendsto_atTop.1 Real.tendsto_log_atTop) (4*Real.log D/b)] with R hR hLogR
    have hR1:1<R:=lt_of_lt_of_le (by norm_num) hR
    have hRpos:0<R:=by linarith
    have hLogRpos:0<Real.log R:=Real.log_pos hR1
    apply EReal.coe_le_coe
    apply (div_le_iff₀ hLogRpos).2
    have hMom:=HC R hR1.le
    have hCap:actualOpenRealMoment σ p R≤D*R^(b/2):=
      hMom.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    by_cases hZ:actualOpenRealMoment σ p R=0
    · rw[hZ,Real.log_zero];positivity
    · have hPos:0<actualOpenRealMoment σ p R:=lt_of_le_of_ne (actualOpenRealMoment_nonneg σ p R) (fun he=>hZ he.symm)
      have H:=Real.log_le_log hPos hCap
      rw[Real.log_mul hD.ne' (Real.rpow_pos_of_pos hRpos _).ne',Real.log_rpow hRpos] at H
      have hLR:= (div_le_iff₀ hb).1 hLogR
      linarith
  have hUpper:=limsup_le_of_le (f:=atTop) (u:=fun R:ℝ=>((Real.log (actualOpenRealMoment σ p R)/Real.log R:ℝ):EReal)) (h:=hApprox)
  have hb':b≤3*b/4:=EReal.coe_le_coe_iff.1 ((h p (by linarith)).trans hUpper)
  linarith

theorem actual_projection_Lp_counterexample {d:ℕ}(hd:0<d){p₀:ℝ}(hp₀:2<p₀):
    ∃μ:Measure (EVec d),IsProbabilityMeasure μ ∧ μ (closedBall 0 2)ᶜ=0 ∧
      MemLp (fourierMeasure μ) (ENNReal.ofReal p₀) volume ∧
      ¬actualOpenFlattening (μ.map (paraboloidMap (d:=d))):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hp:0<p₀:=by linarith
  let α:ℝ:=((d:ℝ)/p₀+(d:ℝ)/2)/2
  have h1:(d:ℝ)/p₀<(d:ℝ)/2:=(div_lt_div_iff₀ hp (by norm_num)).2 (by nlinarith)
  have hα:0<α:=by dsimp[α];positivity
  have hαd:α<(d:ℝ)/2:=by dsimp[α];linarith
  have hαp:(d:ℝ)<α*p₀:=(div_lt_iff₀ hp).1 (by dsimp[α];linarith)
  obtain ⟨μ,hμ,hSupp,⟨C,hC,hDecay⟩,hGrowth⟩:=actual_paraboloid_decay_counterexample hd hα hαd
  letI:IsProbabilityMeasure μ:=hμ
  exact ⟨μ,hμ,hSupp,actual_fourier_decay_memLp μ hα hp hC hαp hDecay,
    actual_positive_log_growth_not_flattening _ (lt_min (by linarith) zero_lt_one) hGrowth⟩

end
end R545.Actual
