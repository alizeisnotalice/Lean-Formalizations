module

public import Gap.Selection.PhysicalDefectForm

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Moving

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Subtract the global weighted mean as an actual constant graph vector. -/
def centerRoundGraph (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] :
    RoundDomain n →L[ℝ] RoundDomain n :=
  ContinuousLinearMap.id ℝ _ -
    (((lpMean (weighted ρ)).comp (weightedH2Value p)).smulRight (oneGraph n))

theorem centerRoundGraph_apply (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)]
    (u : RoundDomain n) :
    centerRoundGraph p u = u-lpMean (weighted ρ) (weightedH2Value p u) • oneGraph n := rfl

theorem weightedValue_centerRoundGraph (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)]
    (u : RoundDomain n) :
    weightedH2Value p (centerRoundGraph p u) = (centeredGraphValue p u).val := by
  rw [centerRoundGraph_apply,map_sub,map_smul,weightedValue_oneGraph]
  rfl

theorem centeredGraphValue_centerRoundGraph (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)]
    (u : RoundDomain n) :
    centeredGraphValue p (centerRoundGraph p u) = centeredGraphValue p u := by
  change centerWeightedValue ρ (weightedH2Value p (centerRoundGraph p u)) = _
  rw [weightedValue_centerRoundGraph,centerWeightedValue_of_centered _ (centeredGraphValue p u).property]

theorem weightedX_centerRoundGraph (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)]
    (hρ : Continuous ρ) (s : ℝ) (u : RoundDomain n) :
    weightedH2X p hρ s (centerRoundGraph p u) = weightedH2X p hρ s u := by
  rw [centerRoundGraph_apply,map_sub,map_smul,weightedX_oneGraph,smul_zero,sub_zero]

private theorem weightedL_oneGraph (p : RoundDensityBounds ρ) (hA : Continuous A) :
    weightedH2L p A hA (oneGraph n) = 0 := by
  apply Lp.ext
  have hL := weightedH2L_smooth_ae p hA (f := fun _ => (1 : ℝ)) contDiff_const
  filter_upwards [hL,Lp.coeFn_zero (E := ℝ) (p := 2) (μ := weighted ρ)] with x hx h₀
  rw [show weightedH2L p A hA (oneGraph n) x = Lop A (fun _ => 1) x from hx,h₀]
  have hz : gradS (fun _ : Amb n => (1 : ℝ)) = fun _ => 0 := by
    funext y
    simp [gradS,gradient]
  rw [Lop,hessS,covD,hz]
  simp

theorem physicalGraphEnergy_centerRoundGraph (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] (u : RoundDomain n) :
    physicalGraphEnergy p hPair (centerRoundGraph p u) = physicalGraphEnergy p hPair u := by
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  have hL : L (centerRoundGraph p u) = L u := by
    rw [centerRoundGraph_apply,map_sub,map_smul]
    change L u - lpMean (weighted ρ) (V u) • weightedH2L p A hPair.2.1.continuous (oneGraph n) = _
    rw [weightedL_oneGraph,smul_zero,sub_zero]
  have hMean : ⟪L u,lpOne (weighted ρ)⟫_ℝ = 0 := by
    rw [← weightedValue_oneGraph p]
    have h := Geometry.weighted_graph_L_symm hn hPair p u (oneGraph n)
    change ⟪L u,V (oneGraph n)⟫_ℝ = _
    rw [h,weightedL_oneGraph,inner_zero_left]
  change ⟪L (centerRoundGraph p u),V (centerRoundGraph p u)⟫_ℝ = ⟪L u,V u⟫_ℝ
  rw [hL,weightedValue_centerRoundGraph]
  change ⟪L u,(centerWeightedValue ρ (V u)).val⟫_ℝ = _
  rw [centerWeightedValue_val,inner_sub_right,real_inner_smul_right,hMean,mul_zero,sub_zero]

theorem physicalGraphDefect_centerRoundGraph (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] (u : RoundDomain n) :
    physicalGraphDefect p hPair (centerRoundGraph p u) (centerRoundGraph p u) =
      physicalGraphDefect p hPair u u := by
  have h := physicalGraph_energy_eq p hPair (centerRoundGraph p u)
  rw [physicalGraphEnergy_centerRoundGraph hn hPair,centeredGraphValue_centerRoundGraph,
    physicalGraph_energy_eq p hPair u] at h
  exact (add_right_cancel h).symm

end YauGap.Selection
