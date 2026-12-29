module
public import R532.ActualOSWConcentratedLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswPruned_row_upper_general (ν:Measure ℂ)[IsProbabilityMeasure ν]
    (G:Set (ℂ × ℂ)){K' K s se:ℝ}(hK:0 ≤ K)(hThin:oswPhysicalThin ν G K s)
    (n:ℕ)(a:ℝ)(x:ℂ)(hx:x∈oswBox):
    ν.real {y|(x,y)∈oswPrunedAt ν G K' se n a} ≤ 
      ((oswPrunedLabels ν G K' se n a x).card:ℝ)*(K*(3*rwScale 2 n)^s):=by
  let I:=oswPrunedLabels ν G K' se n a x
  let H:=oswH ν G K' se n
  let S:Bool × (ℤ × ℤ) → Set ℂ:=fun q=>oswSection H (oswGridStrip n q.1 q.2) x
  have hU:∀q∈I,ν.real (S q) ≤ K*(3*rwScale 2 n)^s:=by
    intro q hq
    have hh:=Finset.mem_filter.mp ((oswAllHeavyLabels_mem ν G K' se n x q).1 (Finset.mem_filter.mp hq).1)
    let T:=oswGridStrip n q.1 q.2
    obtain ⟨p,u,hu,hCov⟩:=oswStrip_physicalTube_cover q.1 (rwScale 2 n*q.2.1) (rwScale 2 n*q.2.2) (3*rwScale 2 n)
    have hSt:T ⊆ oswPhysicalTube p u (3*rwScale 2 n):=hCov
    have hMass:=hThin x hx p u hu _ (by have :=rwScale_pos (show 0<(2:ℕ) by norm_num) n;positivity) (hSt hh.2.1)
    have hSub:S q ⊆ oswSection G (oswPhysicalTube p u (3*rwScale 2 n)) x:=oswSection_mono Set.inter_subset_left hSt _
    have HB:0 ≤ K*(3*rwScale 2 n)^s:=mul_nonneg hK (Real.rpow_nonneg (by have :=rwScale_pos (show 0<(2:ℕ) by norm_num) n;positivity) _)
    simpa only [Measure.real,ENNReal.toReal_ofReal HB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hSub).trans hMass)
  rw [oswPrunedAt_section]
  calc
    _  ≤  ∑ q ∈ I,ν.real (S q):=measureReal_biUnion_finset_le _ _
    _  ≤  ∑_q∈I,K*(3*rwScale 2 n)^s:=Finset.sum_le_sum hU
    _ = _:=by simp [I,nsmul_eq_mul]

/-- Actual concentrated-side lower product mass from majority
rows with true pruned mass. Combines finite actual pair
multiplicity, original thinness, and Borel Fubini. -/
theorem oswConcentrated_majority_lower_general (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)
    {K K' s se:ℝ}(hK:0<K)(hThin:oswPhysicalThin ν G K s)
    (n:ℕ){a R b κ:ℝ}(ha:0 ≤ a)(hb:0 ≤ b)(hκ:0<κ)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (A:Set ℂ)(hA:MeasurableSet A)(hBox:A ⊆ oswBox)
    (hMajor:A ⊆ oswMajorityConcentrated ν G K' se n a R)
    (hY:∀x∈A,b ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' se n a}):
    (a*b/(6*(K*(3*rwScale 2 n)^s)*(14*(24/κ+1))))*μ.real A ≤ 
      (μ.prod ν).real (oswConcentratedAt ν G K' se n a R):=by
  let B:=K*(3*rwScale 2 n)^s
  let L:ℝ:=14*(24/κ+1)
  have hB:0<B:=mul_pos hK (Real.rpow_pos_of_pos (by have :=rwScale_pos (show 0<(2:ℕ) by norm_num) n;positivity) _)
  have hL:0<L:=by dsimp[L];positivity
  have hDen:0<6*B*L:=by positivity
  apply oswMeasured_row_lower μ ν (oswConcentratedAt_measurable ν hG K' se n a R) hA (div_nonneg (mul_nonneg ha hb) hDen.le)
  intro x hx
  let P:ℝ:=(oswPrunedLabels ν G K' se n a x).card
  let Q:ℝ:=(oswConcentratedLabels ν G K' se n a R x).card
  let U:ℝ:=ν.real {y|(x,y)∈oswConcentratedAt ν G K' se n a R}
  have hP:b ≤ P*B:=(hY x hx).trans (oswPruned_row_upper_general ν G hK.le hThin n a x (hBox hx))
  have hQ:P ≤ 2*Q:=by
    have h:(oswPrunedLabels ν G K' se n a x).card ≤ 2*(oswConcentratedLabels ν G K' se n a R x).card:=hMajor hx
    dsimp[P,Q]
    exact_mod_cast h
  have hLQ:Q*(a/3) ≤ L*U:=oswConcentrated_row_mass ν hG K' se n a R x hκ (hSep x)
  apply (div_le_iff₀ hDen).2
  have H1:=mul_le_mul_of_nonneg_left hP ha
  have H2:=mul_le_mul_of_nonneg_right hQ (mul_nonneg ha hB.le)
  have H3:=mul_le_mul_of_nonneg_left hLQ (show 0 ≤ 6*B by positivity)
  nlinarith only [H1,H2,H3]

end
end R532
