module
public import R532.ActualOSWQuantitativeStep

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

structure OSWIterationStep (s t η e:ℝ) (N:ℕ):Prop where
  positive : 0 < s
  dim_lt : s < t
  dim_le_one : s+η ≤ 1
  gain_gap : 14*η < t-s
  gain_loss : 6*η+14*η/(t-s)<e
  weak : ∀n ≥ N,∀D:OSWStripConfig s t e n,¬oswStripWeakFailure D

/-- Iteration of the actual quantitative improvement. The common
constant increases by a fixed real power at each step, preserving the
explicit polynomial dependence on all input constants. -/
theorem osw_iterate_fixed_gain {s₀ t η e:ℝ} (hη:0 < η) (ht2:t < 2) (hE:5*η < e)
    (Nextra k:ℕ) (hSteps:∀j < k,OSWIterationStep (s₀+(j:ℝ)*η) t η e Nextra):
    ∃p:ℝ,1 ≤ p ∧ ∀B:ℝ,2 ≤ B → ∀ (μ ν:Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      ∀G:Set (ℂ × ℂ),MeasurableSet G → G⊆oswBox ×ˢ oswBox → 
      ∀K C κ ε:ℝ,0 < K → 0 < C → 0 < κ → 0 < ε → K ≤ B → C ≤ B → 1/κ ≤ B → 1/ε ≤ B → 
      (∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|) → 
      oswPhysicalThin ν G K s₀ → oswPhysicalThin μ (Prod.swap ⁻¹' G) K s₀ → 
      (∀y:ℂ,∀r > 0,μ.real (ball y r) ≤ C*r^t) → 
      (∀y:ℂ,∀r > 0,ν.real (ball y r) ≤ C*r^t) → 
      1-2*ε ≤ (μ.prod ν).real G → 
      ∃F:Set (ℂ × ℂ),MeasurableSet F ∧ F⊆G ∧ 1-2*(5:ℝ)^k*ε ≤ (μ.prod ν).real F ∧ 
        oswPhysicalThin ν F (B^p) (s₀+(k:ℝ)*η) ∧ 
        oswPhysicalThin μ (Prod.swap ⁻¹' F) (B^p) (s₀+(k:ℝ)*η):=by
  induction k with
  |zero=>
    refine ⟨1,by norm_num,?_⟩
    intro B hB μ ν hμ hν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
    refine ⟨G,hG,Set.Subset.rfl,?_,?_,?_⟩
    · simpa using hMass
    · simpa using oswPhysicalThin_enlarge ν G hKB hThin
    · simpa using oswPhysicalThin_enlarge μ (Prod.swap ⁻¹' G) hKB hRev
  |succ k ih=>
    obtain ⟨p,hp,hI⟩:=ih (fun j hj=>hSteps j (by omega))
    let s:=s₀+(k:ℝ)*η
    have hStep:OSWIterationStep s t η e Nextra:=hSteps k (by omega)
    obtain ⟨q,hq,hNext⟩:=osw_quantitative_step hStep.positive (by linarith [hStep.dim_le_one])
      hStep.dim_lt ht2 hη hStep.gain_gap hE hStep.gain_loss hStep.dim_le_one Nextra hStep.weak
    refine ⟨p*q,one_le_mul_of_one_le_of_one_le hp hq,?_⟩
    intro B hB μ ν hμ hν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
    obtain ⟨F,hF,hFG,hFM,hFT,hFR⟩:=hI B hB μ ν G hG hBox K C κ ε hK hC hκ hε hKB hCB hκB hεB hSep hThin hRev hFrostμ hFrostν hMass
    let L:=B^p
    have hB1:1 ≤ B:=by linarith
    have hBp:0 < B:=by linarith
    have hBL:B ≤ L:=by
      rw [←Real.rpow_one B]
      exact Real.rpow_le_rpow_of_exponent_le hB1 hp
    let ε':=(5:ℝ)^k*ε
    have hε':0 < ε':=by positivity
    have hε'B:1/ε' ≤ L:=by
      have hεle:ε ≤ ε':=by dsimp[ε'];exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num : (1:ℝ)≤5))
      exact (one_div_le_one_div_of_le hε hεle).trans (hεB.trans hBL)
    have hFM':1-2*ε'≤(μ.prod ν).real F:=by dsimp[ε'];nlinarith only [hFM]
    obtain ⟨Z,hZ,hZF,hZM,hZT,hZR⟩:=hNext L (hB.trans hBL) μ ν F hF (hFG.trans hBox)
      L C κ ε' (Real.rpow_pos_of_pos hBp _) hC hκ hε' le_rfl (hCB.trans hBL) (hκB.trans hBL) hε'B
      (fun x y hxy=>hSep x y (hFG hxy)) hFT hFR hFrostμ hFrostν hFM'
    refine ⟨Z,hZ,hZF.trans hFG,?_,?_,?_⟩
    · dsimp[ε'] at hZM
      rw [pow_succ]
      nlinarith only [hZM]
    · have he:L^q=B^(p*q):=by dsimp[L];rw [←Real.rpow_mul hBp.le]
      have hs:s+(η:ℝ)=s₀+((k+1:ℕ):ℝ)*η:=by dsimp[s];push_cast;ring
      rw [he,hs] at hZT
      exact hZT
    · have he:L^q=B^(p*q):=by dsimp[L];rw [←Real.rpow_mul hBp.le]
      have hs:s+(η:ℝ)=s₀+((k+1:ℕ):ℝ)*η:=by dsimp[s];push_cast;ring
      rw [he,hs] at hZR
      exact hZR

end
end R532
