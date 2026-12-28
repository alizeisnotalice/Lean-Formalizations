module
public import R552.ActualComparisonClosedSector
public import R552.ActualComparisonEnergyLimits
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_middle_large_p_strict {n : ℕ} (hn : 0<n) (hn2 : n≠2) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    actualBoundaryPotential n p (toothNode n p (actual_middle_node n))<1/(2*toothSlope n p) := by
  let j := actual_middle_node n
  have hj := actualComparisonMiddle_index hn
  let E := actualComparisonEnergyPath n hn p j.val
  have hM : StrictMonoOn E (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro t ht
      exact (actualComparisonEnergyPath_derivative hn p hj.1 hj.2 ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact actualComparisonMiddle_energy_derivative_pos hn hn2 p hp ht
  have h0 := actualComparisonEnergy_at_zero hn p j hj.1 hj.2
  have hTop := actualComparisonEnergy_atTop hn p hj.1 hj.2
  have h01 : toothSlope n p*actualBoundaryPotential n p (toothNode n p j)≤E 1 := by
    apply le_of_tendsto h0
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))]
      with t ht hlt
    exact hM.monotoneOn ht (by norm_num) hlt.le
  have h12 : E 1<E 2 := hM (by norm_num) (by norm_num) (by norm_num)
  have h2Top : E 2≤1/2 := by
    apply ge_of_tendsto hTop
    filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht
    exact hM.monotoneOn (by norm_num) (lt_of_lt_of_le (by norm_num) ht) ht
  have hp0 := toothSlope_pos n p
  apply (lt_div_iff₀ (by positivity : 0<2*toothSlope n p)).mpr
  nlinarith

theorem actual_large_exponent_log_derivative_pos {n : ℕ} (hn : 0<n) (hn2 : n≠2) (p : StrictExponent) (hp : 2<(p:ℝ)) :
    0<deriv (fun q=>Real.log (denominator (n:ℝ) (circleMinimum n) q)) p := by
  have h := actual_rootPotential_log_derivative_lower hn p
  have H := actual_middle_large_p_strict hn hn2 p hp
  exact (mul_pos (by exact_mod_cast hn) (sub_pos.mpr H)).trans_le h

end R552
