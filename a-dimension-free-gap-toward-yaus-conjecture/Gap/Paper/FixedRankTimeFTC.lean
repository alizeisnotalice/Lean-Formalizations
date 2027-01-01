module

public import Gap.Paper.FixedRankHeatEnergy
public import Gap.Geometry.RankThreeEnergySplit
public import Gap.Recovery.VectorPrimitiveDual

/-! # The integrated heat test field on genuine covariant three-tensors -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace Metric YauGap.Recovery
open scoped ContDiff Topology InnerProductSpace Interval

namespace YauGap.Geometry

variable {n k : ℕ}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 2200000

set_option maxHeartbeats 500000 in
theorem fixedRankHeat_timeFTC (hn : 0 < n) {V : Amb n → FixedRank n k}
    (hV : ContDiff ℝ ∞ V) (x : Amb n) {t : ℝ} (ht : 0 ≤ t) :
    let Q := fun r : ℝ => fixedRankRotationHeat hn (Real.toNNReal r) V
    (∫ r in 0..t, fixedRankCasimir (Q r) x) = Q t x - V x := by
  let Q : ℝ → Amb n → FixedRank n k := fun r => fixedRankRotationHeat hn (Real.toNNReal r) V
  let i : ℝ → ℝ × Amb n := fun r => (r,x)
  let q : ℝ × Amb n → FixedRank n k := fun p => Q p.1 p.2
  let d : ℝ × Amb n → FixedRank n k := fun p => fixedRankCasimir (Q p.1) p.2
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hq : Continuous q := fixedRankRotationHeat_joint_continuous hn hV
  have hd : Continuous d := fixedRankCasimir_heat_joint_continuous hn hV
  have hQ : Continuous (fun r => Q r x) := Continuous.comp (g := q) (f := i) hq hi
  have hD : Continuous (fun r => fixedRankCasimir (Q r) x) := Continuous.comp (g := d) (f := i) hd hi
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hQ.continuousOn
    (fun r hr => (fixedRankHeat_derivative_right hn hV x hr.1.le).mono (fun _ hz => hz.le))
    (hD.intervalIntegrable 0 t)
  change (∫ r in 0..t, fixedRankCasimir (Q r) x) = Q t x - Q 0 x at h
  have h₀ : Q 0 = V := by simp only [Q,Real.toNNReal_zero,fixedRankRotationHeat_zero]
  rwa [h₀] at h


end YauGap.Geometry
