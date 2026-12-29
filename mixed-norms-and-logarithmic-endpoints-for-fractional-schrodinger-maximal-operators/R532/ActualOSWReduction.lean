module
public import R532.ActualOSWGoodPrunedRows

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact actual OSW dichotomy reduction to the nonconcentrated
case at a genuinely selected small scale. Excludes the entire
concentrated majority case, not merely one fiber. The remaining
supercritical Furstenberg lower bound is a separate mathematical
step, not postulated in this reduction. -/
theorem oswReduction_nonconcentrated (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {K s t C η κ ε:ℝ}(hK:0<K)(hs:0<s)(hst:s<t)(hC:0<C)
    (hη:0<η)(hε:0<ε)(hηt:14*η<t-s)(hκ:0<κ)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (hThin:oswPhysicalThin ν G K s)(hRev:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (hFrost:∀y:ℂ,∀r>0,ν.real (ball y r) ≤ C*r^t)(Nextra:ℕ):
    ∃K₀ ≥ 1,∀K' ≥ K₀,
      (¬∃F:Set (ℂ × ℂ),MeasurableSet F∧F ⊆ G∧1-5*ε ≤ (μ.prod ν).real F∧oswChartThin ν F K' (s+η)) → 
      1-2*ε ≤ (μ.prod ν).real G → 
      ∃n≥Nextra,∃A:Set ℂ,MeasurableSet A∧A ⊆ oswBox∧(rwScale 2 n)^η/2 ≤ μ.real A∧
      A ⊆ (oswMajorityConcentrated ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))
        ((rwScale 2 n)^(14*η/(t-s))))ᶜ∧
      ∀x∈A,(rwScale 2 n)^(2*η) ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))}:=by
  obtain ⟨N,hN⟩:=oswConcentrated_impossible μ ν hG hBox hK hs hst hC hη hηt hκ hSep hThin hRev hFrost
  have hLim:Tendsto (fun n:ℕ=>(1+14*(24/κ+1))*(rwScale 2 n)^η) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto hη)
  obtain ⟨N',hN'⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))
  -- The geometric-tail scale selection is valid uniformly over the
  -- actual heavy threshold once all earlier scales are excluded.
  have hS:=oswHeavy_exists_scale μ ν hG hBox (show 0 ≤ s+η by linarith) hη hε
      (max (max N N') Nextra)
  -- The original retained pair mass is provided to scale selection.
  -- Build its K0 before selecting n, with hMass supplied below.
  classical
  by_cases hM:1-2*ε ≤ (μ.prod ν).real G
  · obtain ⟨K₁,hK₁,hScale⟩:=hS hM
    refine ⟨max K₁ 1,le_max_right _ _,?_⟩
    intro K' hK' hNot _
    obtain ⟨n,hn,hMass⟩:=hScale K' ((le_max_left _ _).trans hK') hNot
    obtain ⟨A,hA,hAb,hAm,hY⟩:=oswGoodPruned_rows μ ν hG hBox hκ hSep
      ((le_max_right _ _).trans hK') n (hN' n ((le_max_right N N').trans ((le_max_left _ _).trans hn))).le hMass
    let B:=oswMajorityConcentrated ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))
      ((rwScale 2 n)^(14*η/(t-s)))
    have hB:MeasurableSet B:=oswMajorityConcentrated_measurable ν hG _ _ _ _ _
    rcases oswMajority_dichotomy μ A B with hC|hC
    · have hP:(rwScale 2 n)^η/2 ≤ μ.real (A∩B):=(div_le_div_of_nonneg_right hAm (by norm_num)).trans hC
      exact False.elim (hN n ((le_max_left N N').trans ((le_max_left _ _).trans hn)) K' (A∩B) (hA.inter hB)
        (Set.inter_subset_left.trans hAb) Set.inter_subset_right hP (fun x hx=>hY x hx.1))
    · have hP:(rwScale 2 n)^η/2 ≤ μ.real (A \ B):=(div_le_div_of_nonneg_right hAm (by norm_num)).trans hC
      exact ⟨n,(le_max_right _ _).trans hn,A \ B,hA.diff hB,Set.diff_subset.trans hAb,hP,(fun x hx=>hx.2),fun x hx=>hY x hx.1⟩
  · exact ⟨1,le_rfl,fun _ _ _ h=>False.elim (hM h)⟩

end
end R532
