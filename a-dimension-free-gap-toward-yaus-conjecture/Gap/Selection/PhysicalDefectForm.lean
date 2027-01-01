module

public import Gap.Selection.PhysicalGraphResponses
public import Gap.Geometry.HalfGraph

@[expose] public noncomputable section

open MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Moving ContinuousLinearMap

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Pull a Hilbert-space inner product back along two continuous maps. -/
def pullInner {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] (F G : H →L[ℝ] K) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  (((compL ℝ H K ℝ).flip G).comp ((innerSL ℝ).comp F))

/-- The literal graph defect, with the actual stationary stress energy and
the variance of a single weighted mean. -/
def physicalGraphDefect (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] : RoundDomain n →L[ℝ] RoundDomain n →L[ℝ] ℝ :=
  pullInner (weightedH2L p A hPair.2.1.continuous) (weightedH2Value p) -
    (1/2 : ℝ) • pullInner (centeredGraphValue p) (centeredGraphValue p)

def physicalGraphEnergy (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    (v : RoundDomain n) : ℝ :=
  ⟪weightedH2L p A hPair.2.1.continuous v,weightedH2Value p v⟫_ℝ

theorem physicalGraphDefect_apply (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (u v : RoundDomain n) :
    physicalGraphDefect p hPair u v =
      ⟪weightedH2L p A hPair.2.1.continuous u,weightedH2Value p v⟫_ℝ -
        (1/2)*⟪centeredGraphValue p u,centeredGraphValue p v⟫_ℝ := rfl

theorem physicalGraph_energy_eq (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (u : RoundDomain n) :
    physicalGraphEnergy p hPair u = physicalGraphDefect p hPair u u +
      (1/2)*‖centeredGraphValue p u‖^2 := by
  rw [physicalGraphDefect_apply, real_inner_self_eq_norm_sq]
  unfold physicalGraphEnergy
  ring

theorem physicalGraph_defect_symm (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (u v : RoundDomain n) :
    physicalGraphDefect p hPair u v = physicalGraphDefect p hPair v u := by
  rw [physicalGraphDefect_apply, physicalGraphDefect_apply]
  exact congrArg₂ (·-·) (Geometry.weighted_graph_L_symm hn hPair p u v)
    (congrArg ((1/2 : ℝ)*·) (real_inner_comm _ _))

theorem physicalGraph_defect_nonneg (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (u : RoundDomain n) :
    0 ≤ physicalGraphDefect p hPair u u := by
  have h := Geometry.weighted_graph_half hn hPair p u
  rw [physicalGraphDefect_apply, real_inner_self_eq_norm_sq]
  change 0 ≤ physicalGraphEnergy p hPair u - (1/2)*‖Geometry.weightedCenteredValue p u‖^2
  unfold physicalGraphEnergy
  linarith only [h]

theorem physicalGraph_defect_cross (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (t : ℝ) (u : RoundDomain n) :
    0 ≤ physicalGraphDefect p hPair (logScaleGraphP p hPair.1.continuous t u)
      (logScaleGraphR p hPair.1.continuous t u) := by
  let v := logScaleGraphP p hPair.1.continuous t u
  let w := logScaleGraphR p hPair.1.continuous t u
  let V := weightedH2Value p
  let L := weightedH2L p A hPair.2.1.continuous
  let X := weightedH2X p hPair.1.continuous (Real.exp (-t))
  let C := centeredGraphValue p
  have hRel : X v = V w := logScaleGraph_XP_value hn p hPair.1.continuous t u
  have hMeanW : lpMean (weighted ρ) (V w) = 0 := by
    rw [← hRel, ← centeredWeighted_iff]
    exact weighted_graph_X_centered hn hPair p (Real.exp (-t)) v
  have hW : (C w).val = V w := by
    change (centerWeightedValue ρ (V w)).val = _
    rw [centerWeightedValue_val, hMeanW, zero_smul, sub_zero]
  have hInner : ⟪C v,C w⟫_ℝ = ⟪V v,V w⟫_ℝ := by
    change ⟪(C v).val,(C w).val⟫_ℝ = _
    rw [hW]
    change ⟪(centerWeightedValue ρ (V v)).val,V w⟫_ℝ = _
    rw [centerWeightedValue_val,inner_sub_left,real_inner_smul_left]
    change _ - (lpMean (weighted ρ) (V v))*(lpMean (weighted ρ) (V w)) = _
    rw [hMeanW,mul_zero,sub_zero]
  have hHalf := weighted_cross_ge_half hn p hPair (Real.exp_pos (-t)) v
  rw [hRel] at hHalf
  change 0 ≤ physicalGraphDefect p hPair v w
  rw [physicalGraphDefect_apply,hInner]
  linarith only [hHalf]

end YauGap.Selection
