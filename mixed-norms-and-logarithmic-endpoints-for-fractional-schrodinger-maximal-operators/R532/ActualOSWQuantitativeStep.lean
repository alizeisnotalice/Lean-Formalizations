module
public import R532.ActualOSWQuantitativeCutoff
public import R532.ActualOSWWeakUniform

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswPhysicalThin_subset (ν:Measure ℂ){F G:Set (ℂ × ℂ)} (hFG:F⊆G)
    {K s:ℝ} (h:oswPhysicalThin ν G K s):oswPhysicalThin ν F K s:=by
  intro x hx p u hu r hr hTube
  exact (measure_mono (oswSection_mono hFG Set.Subset.rfl x)).trans (h x hx p u hu r hr hTube)

theorem oswPhysicalThin_enlarge (ν:Measure ℂ) (G:Set (ℂ × ℂ)){K L s:ℝ}
    (hKL:K ≤ L) (h:oswPhysicalThin ν G K s):oswPhysicalThin ν G L s:=by
  intro x hx p u hu r hr hTube
  exact (h x hx p u hu r hr hTube).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg hr.le _)))

theorem oswPhysicalThin_lower_exponent (ν:Measure ℂ)[IsProbabilityMeasure ν](G:Set (ℂ × ℂ)){K s t:ℝ}
    (hK:1 ≤ K) (ht:0 ≤ t) (hst:t ≤ s) (h:oswPhysicalThin ν G K s):oswPhysicalThin ν G K t:=by
  intro x hx p u hu r hr hTube
  by_cases hr1:r ≤ 1
  · exact (h x hx p u hu r hr hTube).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hst) (zero_le_one.trans hK)))
  · have hR:1 ≤ r^t:=Real.one_le_rpow (le_of_not_ge hr1) ht
    have HK:1 ≤ K*r^t:=one_le_mul_of_one_le_of_one_le hK hR
    exact (measure_mono (Set.subset_univ _)).trans (by simpa only [measure_univ,ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal HK)

theorem osw_swap_real (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)} (hG:MeasurableSet G):
    (ν.prod μ).real (Prod.swap ⁻¹' G)=(μ.prod ν).real G:=by
  unfold Measure.real
  congr 1
  rw [←Measure.map_apply measurable_swap hG,Measure.prod_swap]

theorem osw_inter_real_lower (μ:Measure (ℂ × ℂ))[IsProbabilityMeasure μ]
    {F G:Set (ℂ × ℂ)} (hF:MeasurableSet F) (hG:MeasurableSet G){ε:ℝ}
    (h1:1-5*ε ≤ μ.real F) (h2:1-5*ε ≤ μ.real G):
    1-10*ε ≤ μ.real (F∩G):=by
  have h:=measureReal_inter_add_sdiff (μ:=μ) (s:=F) hG (by finiteness)
  have hFG:μ.real (F\G) ≤ μ.real Gᶜ:=measureReal_mono (Set.diff_subset_compl _ _)
  have hC:=measureReal_add_measureReal_compl (μ:=μ) hG
  have hu:μ.real Set.univ=1:=by simp [Measure.real]
  rw [hu] at hC
  linarith

/-- A single genuine two-direction self-improvement with explicit
polynomial bound and no nonuniform limit argument. The only missing
theorem at this interface is the separately proved weak exclusion. -/
theorem osw_quantitative_step {s t η e:ℝ}
    (hs:0 < s) (hs1:s ≤ 1) (hst:s < t) (ht2:t < 2) (hη:0 < η)
    (hηt:14*η < t-s) (hE:5*η < e) (hLoss:6*η+14*η/(t-s)<e) (hη1:s+η ≤ 1)
    (Nextra:ℕ) (hWeak:∀n ≥ Nextra,∀D:OSWStripConfig s t e n,¬oswStripWeakFailure D):
    ∃p:ℝ,1 ≤ p ∧ ∀B:ℝ,2 ≤ B → ∀(μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν], 
      ∀G:Set (ℂ × ℂ),MeasurableSet G → G⊆oswBox ×ˢ oswBox → 
      ∀K C κ ε:ℝ,0 < K → 0 < C → 0 < κ → 0 < ε → K ≤ B → C ≤ B → 1/κ ≤ B → 1/ε ≤ B → 
      (∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|) → 
      oswPhysicalThin ν G K s → oswPhysicalThin μ (Prod.swap ⁻¹' G) K s → 
      (∀y:ℂ,∀r > 0,μ.real (ball y r) ≤ C*r^t) → 
      (∀y:ℂ,∀r > 0,ν.real (ball y r) ≤ C*r^t) → 
      1-2*ε ≤ (μ.prod ν).real G → 
      ∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-10*ε ≤ (μ.prod ν).real F ∧ 
        oswPhysicalThin ν F (B^p) (s+η) ∧ oswPhysicalThin μ (Prod.swap ⁻¹' F) (B^p) (s+η):=by
  obtain ⟨p,hp,hCut⟩:=osw_quantitative_cutoff hs.le hs1 hst ht2.le hη hηt hE hLoss Nextra
  refine ⟨p+2,by linarith,?_⟩
  intro B hB μ ν hμ hν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
  have hB1:1 ≤ B:=by linarith
  have hBp:0 < B:=by linarith
  obtain ⟨N,hN,hNumeric,hSumm,hTail,hKcut⟩:=hCut B hB
  have hε':1/B ≤ ε:=by
    apply (div_le_iff₀ hBp).2
    have H:= (div_le_iff₀ hε).1 hεB
    linarith only [H]
  let L:=B^p
  have hL:1 ≤ L:=Real.one_le_rpow hB1 hp.le
  have hF:∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-5*ε ≤ (μ.prod ν).real F ∧ oswChartThin ν F L (s+η):=by
    by_contra hNot
    obtain ⟨n,hn,D,hD⟩:=osw_failure_cutoff μ ν hG hBox hK hs hst ht2 hC hκ hε hη hηt hE hLoss hSep hThin hRev
      hFrostμ hFrostν N (hNumeric K C κ hK hC hκ hKB hCB hκB) (hTail.trans_le hε') hSumm hL hKcut hNot hMass
    exact hWeak n (hN.trans hn) D hD
  let G':Set (ℂ × ℂ):=Prod.swap ⁻¹' G
  have hG':MeasurableSet G':=hG.preimage measurable_swap
  have hBox':G'⊆oswBox ×ˢ oswBox:=fun p hp=>⟨(hBox hp).2,(hBox hp).1⟩
  have hSep':∀x y,(x,y)∈G' → κ ≤ max |y.re-x.re| |y.im-x.im|:=by
    intro x y hxy
    exact (hSep y x hxy).trans_eq (by rw [abs_sub_comm x.re,abs_sub_comm x.im])
  have hSwapG:Prod.swap ⁻¹' G'=G:=by ext p;cases p;rfl
  have hThin':oswPhysicalThin ν (Prod.swap ⁻¹' G') K s:=by rwa [hSwapG]
  have hMass':1-2*ε ≤ (ν.prod μ).real G':=by
    change _ ≤ (ν.prod μ).real (Prod.swap ⁻¹' G)
    rwa [osw_swap_real μ ν hG]
  have hF':∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G' ∧ 1-5*ε ≤ (ν.prod μ).real F ∧ oswChartThin μ F L (s+η):=by
    by_contra hNot
    obtain ⟨n,hn,D,hD⟩:=osw_failure_cutoff ν μ hG' hBox' hK hs hst ht2 hC hκ hε hη hηt hE hLoss hSep' hRev hThin'
      hFrostν hFrostμ N (hNumeric K C κ hK hC hκ hKB hCB hκB) (hTail.trans_le hε') hSumm hL hKcut hNot hMass'
    exact hWeak n (hN.trans hn) D hD
  obtain ⟨F,hF,hFG,hFM,hFT⟩:=hF
  obtain ⟨Q,hQ,hQG,hQM,hQT⟩:=hF'
  let F':=F∩(Prod.swap ⁻¹' Q)
  have hF':MeasurableSet F':=hF.inter (hQ.preimage measurable_swap)
  have hF'G:F'⊆G:=Set.inter_subset_left.trans hFG
  have hF'M:1-10*ε ≤ (μ.prod ν).real F':=
    osw_inter_real_lower _ hF (hQ.preimage measurable_swap) hFM (by rwa [osw_swap_real ν μ hQ])
  have hPower:L*4^(s+η) ≤ B^(p+2):=by
    have h4:(4:ℝ)^(s+η) ≤ 4:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hη1
    have hB4:(4:ℝ) ≤ B^2:=by nlinarith
    rw [Real.rpow_add hBp,Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (h4.trans hB4) (by positivity)
  have hFthin:=oswChartThin_to_physical ν F (hFG.trans hBox) hL (by positivity : 0 ≤ s+η) hFT
  have hQthin:=oswChartThin_to_physical μ Q (hQG.trans hBox') hL (by positivity : 0 ≤ s+η) hQT
  have hF'sub:Prod.swap ⁻¹' F'⊆Q:=by
    intro p hp;exact hp.2
  exact ⟨F',hF',hF'G,hF'M,oswPhysicalThin_enlarge ν _ hPower (oswPhysicalThin_subset ν Set.inter_subset_left hFthin),
    oswPhysicalThin_enlarge μ _ hPower (oswPhysicalThin_subset μ hF'sub hQthin)⟩

end
end R532
