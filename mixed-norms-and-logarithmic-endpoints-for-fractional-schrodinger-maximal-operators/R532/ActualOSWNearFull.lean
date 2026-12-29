module
public import R532.ActualOSWQuantitativeIterate

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Quantitative near-full physical thin tubes, the exact
self-improvement and iteration needed in OS23 Proposition 3.6.
The fixed pointwise weak theorem appears only at its explicit
separate interface; no radial projection assumption is made. -/
theorem osw_nearFull_of_pointwise {s₀ σ t:ℝ}
    (hs₀:0 < s₀) (hsσ:s₀ < σ) (hσ1:σ < 1) (hσt:σ < t) (ht2:t < 2)
    (hPoint:∀s∈Icc s₀ σ,OSWWeakConclusion s t):
    ∃p A:ℝ,1 ≤ p ∧ 0 < A ∧ ∀B:ℝ,2 ≤ B → ∀ (μ ν:Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀G:Set (ℂ × ℂ),MeasurableSet G → G⊆oswBox ×ˢ oswBox → 
      ∀K C κ ε:ℝ,0 < K → 0 < C → 0 < κ → 0 < ε → K ≤ B → C ≤ B → 1/κ ≤ B → 1/ε ≤ B → 
      (∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|) → 
      oswPhysicalThin ν G K s₀ → oswPhysicalThin μ (Prod.swap ⁻¹' G) K s₀ → 
      (∀y:ℂ,∀r > 0,μ.real (ball y r) ≤ C*r^t) → 
      (∀y:ℂ,∀r > 0,ν.real (ball y r) ≤ C*r^t) → 
      1-2*ε ≤ (μ.prod ν).real G → 
      ∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-A*ε ≤ (μ.prod ν).real F ∧ 
        oswPhysicalThin ν F (B^p) σ ∧ oswPhysicalThin μ (Prod.swap ⁻¹' F) (B^p) σ:=by
  obtain ⟨e,he,he1,N,hWeak⟩:=oswStripWeak_uniform_of_pointwise hPoint
  let d:=t-σ
  let c:=6+14/d
  have hd:0 < d:=sub_pos.mpr hσt
  have hc:0 < c:=by dsimp[c];positivity
  let η:=min ((1-σ)/2) (min (d/28) (e/(2*c)))
  have hη:0 < η:=lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hη1:η ≤ (1-σ)/2:=min_le_left _ _
  have hη2:η ≤ d/28:=(min_le_right _ _).trans (min_le_left _ _)
  have hη3:η ≤ e/(2*c):=(min_le_right _ _).trans (min_le_right _ _)
  have hBudget:η*c ≤ e/2:=by
    have h:η*(2*c) ≤ e:=(le_div_iff₀ (by positivity : 0 < 2*c)).1 hη3
    nlinarith only [h]
  have hE:5*η < e:=by
    have h:6*η ≤ η*c:=by dsimp[c];nlinarith [mul_nonneg hη.le (show 0 ≤ 14/d by positivity)]
    linarith only [h,hBudget,he,hη]
  let k:=⌈(σ-s₀)/η⌉₊
  have hTarget:σ ≤ s₀+(k:ℝ)*η:=by
    have h:(σ-s₀)/η ≤ (k:ℝ):=Nat.le_ceil _
    linarith only [(div_le_iff₀ hη).1 h]
  have hSteps:∀j < k,OSWIterationStep (s₀+(j:ℝ)*η) t η e N:=by
    intro j hj
    let s:=s₀+(j:ℝ)*η
    have hj':(j:ℝ)<(σ-s₀)/η:=Nat.lt_ceil.mp hj
    have hsσ':s < σ:=by dsimp[s];linarith [(lt_div_iff₀ hη).1 hj']
    have hs₀':s₀ ≤ s:=by dsimp[s];exact le_add_of_nonneg_right (by positivity)
    have hs:0 < s:=hs₀.trans_le hs₀'
    have hsT:s < t:=hsσ'.trans hσt
    have hSep:14*η < t-s:=by dsimp[d] at hη2;linarith
    have hGain:6*η+14*η/(t-s)<e:=by
      have hRat:14*η/(t-s) ≤ 14*η/d:=div_le_div_of_nonneg_left (by positivity) hd (by dsimp[d];linarith)
      have hEq:6*η+14*η/d=η*c:=by dsimp[c];ring
      linarith only [hRat,hEq,hBudget,he]
    exact ⟨hs,hsT,by linarith,hSep,hGain,fun n hn D=>hWeak n hn s ⟨hs₀',hsσ'.le⟩ D⟩
  obtain ⟨p,hp,hIter⟩:=osw_iterate_fixed_gain hη ht2 hE N k hSteps
  refine ⟨p,2*(5:ℝ)^k,hp,by positivity,?_⟩
  intro B hB μ ν hμ hν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
  obtain ⟨F,hF,hFG,hFM,hFT,hFR⟩:=hIter B hB μ ν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
  have hP:1 ≤ B^p:=Real.one_le_rpow (by linarith) (by linarith)
  have hσ:0 ≤ σ:=by linarith
  exact ⟨F,hF,hFG,hFM,oswPhysicalThin_lower_exponent ν F hP hσ hTarget hFT,
    oswPhysicalThin_lower_exponent μ (Prod.swap ⁻¹' F) hP hσ hTarget hFR⟩

end
end R532
