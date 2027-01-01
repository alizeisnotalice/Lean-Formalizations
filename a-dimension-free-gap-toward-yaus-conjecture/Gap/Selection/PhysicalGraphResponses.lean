module

public import Gap.Selection.GraphLogScale
public import Gap.Selection.ResponseSequence

@[expose] public noncomputable section

open Filter MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Moving ContinuousLinearMap

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Subtract the one global weighted mean. -/
def centerWeightedValue (ρ : Amb n → ℝ) [IsProbabilityMeasure (weighted ρ)] :
    Lp ℝ 2 (weighted ρ) →L[ℝ] centeredWeighted ρ :=
  (ContinuousLinearMap.id ℝ _ - (lpMean (weighted ρ)).smulRight (lpOne (weighted ρ))).codRestrict _
    (fun f => by
      rw [centeredWeighted_iff]
      change lpMean (weighted ρ) (f-lpMean (weighted ρ) f • lpOne (weighted ρ)) = 0
      rw [map_sub,map_smul,lpMean_one,smul_eq_mul,mul_one,sub_self])

theorem centerWeightedValue_val [IsProbabilityMeasure (weighted ρ)] (f : Lp ℝ 2 (weighted ρ)) :
    (centerWeightedValue ρ f).val = f-lpMean (weighted ρ) f • lpOne (weighted ρ) := rfl

theorem centerWeightedValue_of_centered [IsProbabilityMeasure (weighted ρ)]
    (f : Lp ℝ 2 (weighted ρ)) (hf : f ∈ centeredWeighted ρ) :
    centerWeightedValue ρ f = ⟨f,hf⟩ := by
  apply Subtype.ext
  rw [centerWeightedValue_val, (centeredWeighted_iff f).mp hf, zero_smul, sub_zero]

def centeredGraphValue (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] :
    RoundDomain n →L[ℝ] centeredWeighted ρ :=
  (centerWeightedValue ρ).comp (weightedH2Value p)

/-- The two complementary positive-time filters on the full physical graph.
The value projection used with them centers in the weighted probability. -/
def logScaleGraphP (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (t : ℝ) :
    RoundDomain n →L[ℝ] RoundDomain n :=
  (logScaleGraphInverse p hρ t).comp (weightedH2Value p)

def logScaleGraphR (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (t : ℝ) :
    RoundDomain n →L[ℝ] RoundDomain n :=
  ContinuousLinearMap.id ℝ _ - logScaleGraphP p hρ t

def logScaleGraphX (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsProbabilityMeasure (weighted ρ)] (t : ℝ) :
    RoundDomain n →L[ℝ] centeredWeighted ρ :=
  (weightedH2X p hPair.1.continuous (Real.exp (-t))).codRestrict _
    (fun u => weighted_graph_X_centered hn hPair p (Real.exp (-t)) u)

theorem continuous_logScaleGraphP (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ) :
    Continuous (logScaleGraphP p hρ) :=
  (logScaleGraphInverse_contDiff hn p hρ).continuous.clm_comp continuous_const

set_option synthInstance.maxHeartbeats 120000 in
theorem continuous_logScaleGraphR (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ) :
    Continuous (logScaleGraphR p hρ) := by
  letI : NormedAddCommGroup (RoundDomain n →L[ℝ] RoundDomain n) :=
    ContinuousLinearMap.toNormedAddCommGroup
  exact continuous_const.sub (continuous_logScaleGraphP hn p hρ)

theorem logScaleGraph_split (p : RoundDensityBounds ρ) (hρ : Continuous ρ) (t : ℝ)
    (v : RoundDomain n) : logScaleGraphP p hρ t v + logScaleGraphR p hρ t v = v := by
  change logScaleGraphP p hρ t v + (v-logScaleGraphP p hρ t v) = v
  abel

theorem logScaleGraph_XP_value (hn : 0 < n) (p : RoundDensityBounds ρ) (hρ : Continuous ρ)
    (t : ℝ) (v : RoundDomain n) :
    weightedH2X p hρ (Real.exp (-t)) (logScaleGraphP p hρ t v) =
      weightedH2Value p (logScaleGraphR p hρ t v) := by
  let u := logScaleGraphP p hρ t v
  have hEq : logScaleGraphLoad p hρ t u = weightedH2Value p v :=
    (logScaleGraphLoad_invertible hn p hρ t).self_apply_inverse _
  change weightedH2Value p u +
    (Real.exp (-t) • weightedH2X p hρ 1 u) = weightedH2Value p v at hEq
  change weightedH2X p hρ (Real.exp (-t)) u = weightedH2Value p (v-u)
  rw [weightedH2X_scale,map_sub]
  exact eq_sub_of_add_eq' hEq

theorem logScaleGraph_XP (hn : 0 < n) (hPair : SmoothPair ρ A) (p : RoundDensityBounds ρ)
    [IsProbabilityMeasure (weighted ρ)] (t : ℝ) (v : RoundDomain n) :
    logScaleGraphX hn hPair p t (logScaleGraphP p hPair.1.continuous t v) =
      centeredGraphValue p (logScaleGraphR p hPair.1.continuous t v) := by
  have hEq := logScaleGraph_XP_value hn p hPair.1.continuous t v
  have hC := weighted_graph_X_centered hn hPair p (Real.exp (-t)) (logScaleGraphP p hPair.1.continuous t v)
  rw [hEq] at hC
  change _ = centerWeightedValue ρ (weightedH2Value p (logScaleGraphR p hPair.1.continuous t v))
  rw [centerWeightedValue_of_centered _ hC]
  exact Subtype.ext hEq

private theorem center_weighted_resolvent (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] {s : ℝ} (hs : 0 < s)
    (f : Lp ℝ 2 (weighted ρ)) :
    centerWeightedValue ρ (weightedPhysicalResolvent hn p hPair.1.continuous hs f) =
      centeredWeightedResolvent hn hPair p hs (centerWeightedValue ρ f) := by
  let P := weightedPhysicalResolvent hn p hPair.1.continuous hs
  apply Subtype.ext
  change (centerWeightedValue ρ (P f)).val = P (centerWeightedValue ρ f).val
  rw [centerWeightedValue_val, centerWeightedValue_val,map_sub,map_smul]
  have hOne : P (lpOne (weighted ρ)) = lpOne (weighted ρ) := weighted_resolvent_one hn hPair p hs
  have hμ : lpMean (weighted ρ) (P f) = lpMean (weighted ρ) f := by
    change ⟪lpOne (weighted ρ),P f⟫_ℝ = ⟪lpOne (weighted ρ),f⟫_ℝ
    have hSym := weighted_resolvent_symmetric hn hPair p hs (lpOne (weighted ρ)) f
    change ⟪P (lpOne (weighted ρ)),f⟫_ℝ = ⟪lpOne (weighted ρ),P f⟫_ℝ at hSym
    rw [hOne] at hSym
    exact hSym.symm
  rw [hOne,hμ]

theorem logScaleGraphP_intertwines (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] (t : ℝ) (v : RoundDomain n) :
    centeredGraphValue p (logScaleGraphP p hPair.1.continuous t v) =
      (actualWeightedPoisson hn hPair p).P (Real.exp t)⁻¹ (centeredGraphValue p v) := by
  have hP := logScaleGraphInverse_eq hn p hPair.1.continuous t
  let f := weightedH2Value p v
  change centerWeightedValue ρ (weightedH2Value p (logScaleGraphInverse p hPair.1.continuous t f)) = _
  rw [hP]
  change centerWeightedValue ρ (weightedPhysicalResolvent hn p hPair.1.continuous
    (Real.exp_pos (-t)) f) = _
  rw [center_weighted_resolvent hn hPair p (Real.exp_pos (-t)),
    physical_resolvent_eq_poisson_resolvent hn hPair p (Real.exp_pos (-t)), Real.exp_neg]
  rfl

theorem logScaleGraphR_intertwines (hn : 0 < n) (hPair : SmoothPair ρ A)
    (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)] (t : ℝ) (v : RoundDomain n) :
    centeredGraphValue p (logScaleGraphR p hPair.1.continuous t v) =
      (actualWeightedPoisson hn hPair p).R (Real.exp t)⁻¹ (centeredGraphValue p v) := by
  let T := actualWeightedPoisson hn hPair p
  let s := (Real.exp t)⁻¹
  let f := centeredGraphValue p v
  change centeredGraphValue p (v-logScaleGraphP p hPair.1.continuous t v) = T.R s f
  rw [map_sub, logScaleGraphP_intertwines hn hPair p]
  change f-T.P s f = T.R s f
  exact (eq_sub_of_add_eq' (T.split (inv_pos.mpr (Real.exp_pos t)) f)).symm

/-- Differentiation in the graph norm gives `R P` on the actual
corrected-defect form domain. -/
theorem logScaleGraphP_hasDerivAt (hn : 0 < n) (p : RoundDensityBounds ρ)
    (hρ : Continuous ρ) (t : ℝ) (v : RoundDomain n) :
    HasDerivAt (fun s => logScaleGraphP p hρ s v)
      (logScaleGraphR p hρ t (logScaleGraphP p hρ t v)) t := by
  let Q := logScaleGraphInverse p hρ t
  let P := logScaleGraphP p hρ t
  let R := logScaleGraphR p hρ t
  let V := weightedH2Value p
  let D := weightedH2X p hρ 1
  let σ := Real.exp (-t)
  have h := logScaleGraphInverse_hasDerivAt hn p hρ t (V v)
  change HasDerivAt (fun s => logScaleGraphP p hρ s v) (σ • Q (D (P v))) t at h
  have hXP : σ • D (P v) = V (R v) := by
    have hEq := logScaleGraph_XP_value hn p hρ t v
    rw [weightedH2X_scale] at hEq
    exact hEq
  have hE : σ • Q (D (P v)) = R (P v) := by
    rw [← map_smul, hXP]
    change P (v-P v) = P v-P (P v)
    exact map_sub P v (P v)
  rwa [hE] at h

end YauGap.Selection
