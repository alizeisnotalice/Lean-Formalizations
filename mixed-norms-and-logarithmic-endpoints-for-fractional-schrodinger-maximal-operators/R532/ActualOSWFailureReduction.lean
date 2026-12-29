module
public import R532.ActualOSWWeakCounterexample

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Unconditional actual reduction of failure of the thinness
upgrade to the finite OS29 physical chart weak-gain counterexample.
The missing deep weak-incidence theorem is now isolated exactly
in OSWStripConfig. No such external theorem is assumed here. -/
theorem oswFailure_yields_weak_failure (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {K s t C κ ε e:ℝ}(hK:0<K)(hs:0<s)(hst:s<t)(ht2:t<2)(hC:0<C)(hκ:0<κ)(hε:0<ε)(he:0<e)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (hThin:oswPhysicalThin ν G K s)(hRev:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (hFrostμ:∀y:ℂ,∀r>0,μ.real (ball y r) ≤ C*r^t)
    (hFrostν:∀y:ℂ,∀r>0,ν.real (ball y r) ≤ C*r^t)
    (Nextra:ℕ):
    ∃η>0,∃K₀ ≥ 1,∀K' ≥ K₀,
      (¬∃F:Set (ℂ × ℂ),MeasurableSet F∧F ⊆ G∧1-5*ε ≤ (μ.prod ν).real F∧oswChartThin ν F K' (s+η)) → 
      1-2*ε ≤ (μ.prod ν).real G → 
      ∃n ≥ Nextra,∃D:OSWStripConfig s t e n,oswStripWeakFailure D:=by
  let d:=t-s
  let c:ℝ:=6+14/d
  let η:=min (e/(2*c)) (d/28)
  have hd:0<d:=sub_pos.mpr hst
  have hc:0<c:=by dsimp[c];positivity
  have hη:0<η:=lt_min (div_pos he (by positivity)) (div_pos hd (by norm_num))
  have hη1:η ≤ e/(2*c):=min_le_left _ _
  have hη2:η ≤ d/28:=min_le_right _ _
  have hηt:14*η<t-s:=by dsimp[d] at *;linarith only [hη2,hd]
  have hCη:η*c ≤ e/2:=by
    have H:η*(2*c) ≤ e:=(le_div_iff₀ (by positivity : 0<2*c)).1 hη1
    nlinarith only [H]
  have hLoss:6*η+14*η/(t-s)<e:=by
    have hEq:6*η+14*η/(t-s)=η*c:=by dsimp[c,d];ring
    rw [hEq]
    linarith only [hCη,he]
  have hE:5*η<e:=by
    have H:0 ≤ 14*η/(t-s):=by positivity
    linarith only [hLoss,H,hη]
  obtain ⟨N,hN⟩:=oswDiscrete_to_weak_failure hs (hs.trans hst) hK hC hκ hη hE hLoss hst
  obtain ⟨K₀,hK₀,hRe⟩:=oswReduction_nonconcentrated μ ν hG hBox hK hs hst hC hη hε hηt hκ hSep hThin hRev hFrostν (max N Nextra)
  refine ⟨η,hη,K₀,hK₀,?_⟩
  intro K' hK' hNot hMass
  obtain ⟨n,hn,A,hA,hAb,hAm,hMajor,hY⟩:=hRe K' hK' hNot hMass
  let R:ℝ:=(rwScale 2 n)^(14*η/(t-s))
  have hR:0<R:=Real.rpow_pos_of_pos (rwScale_pos (by norm_num) n) _
  obtain ⟨Q,v,F,hQa,hQm,hQs,hQb,hQr,hTG,hU⟩:=
    oswNonconcentrated_discrete μ ν hG hBox hK hs (hs.trans hst) ht2 hC hκ hSep hThin hFrostμ n hR A hA hAb hAm hMajor hY
  obtain ⟨D,hD⟩:=hN n ((le_max_left _ _).trans hn) Q v F (hQa.trans hAb) hQm hQs hQb hQr hTG hU
  exact ⟨n,(le_max_right _ _).trans hn,D,hD⟩

end
end R532
