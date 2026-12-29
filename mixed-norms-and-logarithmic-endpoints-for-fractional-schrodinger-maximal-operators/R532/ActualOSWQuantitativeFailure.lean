module
public import R532.ActualOSWConcentratedCutoff
public import R532.ActualOSWDiscreteCutoff
public import R532.ActualOSWHeavyCutoff
public import R532.ActualOSWFailureReduction

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The actual seven finite numerical inequalities used in the
original contradiction/reduction at a chosen dyadic scale. No
geometric or Furstenberg conclusion is hidden here. -/
structure OSWCutoffNumeric (n:ℕ) (s t η e K C κ:ℝ):Prop where
  concentrated_radius : (rwScale 2 n)^(14*η/(t-s)) < 1/12
  concentrated_mass : C*(rwScale 2 n)^(t-s-3*η) < 1/6
  concentrated_log : 6*(12*K*3^s*(14*(24/κ+1)))*(102*K*8^s*C*2^t*6^(t-s))*
    (((n:ℝ)+3)^2*(rwScale 2 n)^(5*η)) < 1
  pruned_row_mass : (1+14*(24/κ+1))*(rwScale 2 n)^η ≤ 1
  discrete_point : (12600*C)*(rwScale 2 n)^(e-η) < 1
  discrete_tube : (4*K*3^s*(7*(24/κ+1))*K*8^s)*(rwScale 2 n)^(e-5*η) < 1
  discrete_union : 515*(rwScale 2 n)^(e-6*η-14*η/(t-s)) < 1

/-- Exact failure at a quantitative cutoff produces an actual
OSWStripConfig weak failure, not just a nonuniform-subsequence
version. Every inequality above is the explicit scale factor in the
actual proof. -/
theorem osw_failure_cutoff (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)} (hG:MeasurableSet G) (hBox:G⊆oswBox ×ˢ oswBox)
    {K s t C κ ε e η:ℝ} (hK:0 < K) (hs:0 < s) (hst:s < t) (ht2:t < 2)
    (hC:0 < C) (hκ:0 < κ) (hε:0 < ε) (hη:0 < η)
    (hηt:14*η < t-s) (hE:5*η < e) (hLoss:6*η+14*η/(t-s) < e)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (hThin:oswPhysicalThin ν G K s) (hRev:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (hFrostμ:∀y:ℂ,∀r > 0,μ.real (ball y r) ≤ C*r^t)
    (hFrostν:∀y:ℂ,∀r > 0,ν.real (ball y r) ≤ C*r^t)
    (N:ℕ) (hCut:∀n ≥ N,OSWCutoffNumeric n s t η e K C κ)
    (hTail:(∑' l:ℕ,2*(rwScale 2 (N+l))^η) < ε)
    (hSumm:Summable (fun l:ℕ=>2*(rwScale 2 (N+l))^η))
    {K':ℝ} (hK':1 ≤ K') (hKcut:2/(rwScale 2 N)^(s+η) ≤ K')
    (hNot:¬∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-5*ε ≤ (μ.prod ν).real F ∧ oswChartThin ν F K' (s+η))
    (hMass:1-2*ε ≤ (μ.prod ν).real G):
    ∃n ≥ N,∃D:OSWStripConfig s t e n,oswStripWeakFailure D:=by
  obtain ⟨n,hn,hHeavy⟩:=oswHeavy_exists_scale_cutoff μ ν hG hBox (show 0 ≤ s+η by positivity)
    hη hε N hMass hTail hSumm K' hKcut hNot
  have H:=hCut n hn
  obtain ⟨A,hA,hAb,hAm,hY⟩:=oswGoodPruned_rows μ ν hG hBox hκ hSep hK' n H.pruned_row_mass hHeavy
  let B:=oswMajorityConcentrated ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))
        ((rwScale 2 n)^(14*η/(t-s)))
  have hB:MeasurableSet B:=oswMajorityConcentrated_measurable ν hG _ _ _ _ _
  rcases oswMajority_dichotomy μ A B with hCon|hNon
  · have hP:(rwScale 2 n)^η/2 ≤ μ.real (A∩B):=(div_le_div_of_nonneg_right hAm (by norm_num)).trans hCon
    exact False.elim (oswConcentrated_impossible_cutoff μ ν hG hBox hK hs hst hC hη hηt hκ hSep hThin hRev hFrostν
      n H.concentrated_radius H.concentrated_mass H.concentrated_log K' (A∩B) (hA.inter hB)
      (Set.inter_subset_left.trans hAb) Set.inter_subset_right hP (fun x hx=>hY x hx.1))
  · have hP:(rwScale 2 n)^η/2 ≤ μ.real (A\B):=(div_le_div_of_nonneg_right hAm (by norm_num)).trans hNon
    let R:ℝ:=(rwScale 2 n)^(14*η/(t-s))
    have hR:0 < R:=Real.rpow_pos_of_pos (rwScale_pos (by norm_num) n) _
    obtain ⟨Q,v,F,hQa,hQm,hQs,hQb,hQr,hTG,hU⟩:=
      oswNonconcentrated_discrete μ ν hG hBox hK hs (hs.trans hst) ht2 hC hκ hSep hThin hFrostμ n hR
        (A\B) (hA.diff hB) (Set.diff_subset.trans hAb) hP (fun x hx=>hx.2) (fun x hx=>hY x hx.1)
    obtain ⟨D,hD⟩:=oswDiscrete_to_weak_failure_cutoff hs (hs.trans hst) hK hC hκ hη hE hLoss hst
      n H.discrete_point H.discrete_tube H.discrete_union Q v F (hQa.trans (Set.diff_subset.trans hAb)) hQm hQs hQb hQr hTG hU
    exact ⟨n,hn,D,hD⟩

end
end R532
