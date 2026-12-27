module

public import Mathlib
public import R136Isodiametric

/-!
# Exact normalization of Euclidean Hausdorff measure

The isodiametric inequality supplies the lower estimate for the cost of every
cover. For the reverse estimate, choose disjoint balls of arbitrarily small
diameter covering almost all of the unit ball for Hausdorff measure. The omitted
part has zero cost at each positive cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory MeasureTheory.Measure Metric Set R136
open scoped ENNReal Topology Classical

namespace PTZ.R136

set_option maxHeartbeats 2400000

variable {n : ℕ} [Nonempty (Fin n)]

/-- The volume of a ball converts into the n-th power of its diameter. -/
lemma ball_cost (x : BVSpace n) (r : ℝ) :
    (2^n / unitVolume n) * volume (closedBall x r) = (2 * ENNReal.ofReal r)^n := by
  have h : volume (closedBall x r) = ENNReal.ofReal r ^ n * unitVolume n := by
    rw [EuclideanSpace.volume_closedBall,unitVolume,EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  rw [h,mul_comm (ENNReal.ofReal r ^ n),← mul_assoc,
    ENNReal.div_mul_cancel (unitVolume_pos n).ne' (unitVolume_ne_top n),mul_pow]

/-- Every sufficiently small set pays at least the calibrated volume in Hausdorff cost. -/
lemma ball_hausdorff_lower (n : ℕ) [Nonempty (Fin n)] :
    (2 : ℝ≥0∞)^n ≤ μH[(n:ℝ)] (ball (0 : BVSpace n) 1) := by
  let ν : Measure (BVSpace n) := (2^n / unitVolume n) • (volume : Measure (BVSpace n))
  have h : ν ≤ μH[(n:ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ 1 zero_lt_one
    intro S hS
    have hf := ne_top_of_le_ne_top ENNReal.one_ne_top hS
    rw [ENNReal.rpow_natCast]
    change (2^n / unitVolume n) * volume S ≤ _
    refine (mul_le_mul_right (euclidean_isodiametric S hf) _).trans_eq ?_
    rw [ball_cost,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
      diam,ENNReal.ofReal_toReal hf,ENNReal.ofReal_ofNat,
      ENNReal.mul_div_cancel (by norm_num) (by finiteness)]
  have hb : ν (ball 0 1) = (2 : ℝ≥0∞)^n := by
    exact ENNReal.div_mul_cancel (unitVolume_pos n).ne' (unitVolume_ne_top n)
  exact hb.symm.le.trans (h _)

/-- Disjoint interior balls of diameter at most ε cover the unit ball up to
an n-dimensional Hausdorff null set. -/
lemma fine_ball_cover (n : ℕ) [Nonempty (Fin n)] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (T : Set (BVSpace n)) (r : BVSpace n → ℝ), T.Countable ∧
      T.PairwiseDisjoint (fun x => closedBall x (r x)) ∧
      (∀ x ∈ T, ediam (closedBall x (r x)) ≤ ε) ∧
      (⋃ x ∈ T, closedBall x (r x)) ⊆ ball 0 1 ∧
      μH[(n:ℝ)] (ball 0 1 \ ⋃ x ∈ T, closedBall x (r x)) = 0 := by
  letI := hausdorff_euclidean_haar n
  let B := ball (0 : BVSpace n) 1
  let f := fun x : BVSpace n => Ioo 0 (1 - dist x 0)
  let a := min ε 1
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hp : 0 < a.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' ha
  have hf : ∀ x ∈ B, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ hδ
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (sub_pos.mpr (mem_ball.mp hx)) hδ)
    exact ⟨t,⟨ht,(lt_min_iff.mp ht').1⟩,ht,(lt_min_iff.mp ht').2⟩
  obtain ⟨T,r,hT,_,hr,hnull,hd⟩ := Besicovitch.exists_disjoint_closedBall_covering_ae
    (μH[(n:ℝ)] : Measure (BVSpace n)) f B hf (fun _ => a.toReal / 2) (fun _ _ => by positivity)
  refine ⟨T,r,hT,hd,?_,?_,hnull⟩
  · intro x hx
    apply ediam_closedBall_le.trans
    have h : r x < a.toReal / 2 := (hr x hx).2.2
    have hb : 2 * r x ≤ a.toReal := by linarith
    have ht := ENNReal.ofReal_le_ofReal hb
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal ha] at ht
    exact ht.trans (min_le_left _ _)
  · intro z hz
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp hz
    have h : r x < 1 - dist x 0 := (hr x hx).1.2
    exact mem_ball.mpr ((dist_triangle z x 0).trans_lt (by linarith [mem_closedBall.mp hz]))

/-- The small-scale outer measure of the unit ball cannot exceed the calibrated cost. -/
lemma ball_hausdorff_upper (n : ℕ) [Nonempty (Fin n)] :
    μH[(n:ℝ)] (ball (0 : BVSpace n) 1) ≤ (2 : ℝ≥0∞)^n := by
  let B := ball (0 : BVSpace n) 1
  let m := fun S : Set (BVSpace n) => ediam S ^ (n:ℝ)
  have hexp (S : Set (BVSpace n)) :
      μH[(n:ℝ)] S = ⨆ ε > 0, OuterMeasure.mkMetric'.pre m ε S := by
    simp only [Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,
      OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.iSup_apply,m]
  rw [hexp]
  refine iSup_le fun ε => iSup_le fun hε => ?_
  let P := OuterMeasure.mkMetric'.pre m ε
  obtain ⟨T,r,hT,hd,hr,hsub,hnull⟩ := fine_ball_cover n hε
  let b := fun x => closedBall x (r x)
  let A := ⋃ x ∈ T, b x
  have hz : P (B \ A) = 0 := by
    apply le_antisymm _ (zero_le)
    refine le_trans ?_ hnull.le
    rw [hexp]
    exact le_iSup_of_le ε (le_iSup_of_le hε le_rfl)
  have hp : P B ≤ P A := calc
    P B ≤ P (A ∪ (B \ A)) := measure_mono fun x hx =>
      or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
    _ ≤ P A + P (B \ A) := measure_union_le _ _
    _ = P A := by rw [hz,add_zero]
  let c : ℝ≥0∞ := 2^n / unitVolume n
  have hc (x : T) : P (b x) ≤ c * volume (b x) := by
    refine (OuterMeasure.mkMetric'.pre_le (m := m) (hr x x.property)).trans ?_
    change ediam (closedBall x.val (r x)) ^ (n:ℝ) ≤ _
    rw [ENNReal.rpow_natCast]
    exact (pow_le_pow_left₀ (zero_le) ediam_closedBall_le n).trans_eq (ball_cost x.val _).symm
  refine hp.trans ((measure_biUnion_le P hT b).trans ((ENNReal.tsum_le_tsum hc).trans ?_))
  rw [ENNReal.tsum_mul_left,← measure_biUnion hT hd (fun _ _ => measurableSet_closedBall)]
  exact (mul_le_mul_right (measure_mono (μ := volume) hsub) c).trans_eq
    (ENNReal.div_mul_cancel (unitVolume_pos n).ne' (unitVolume_ne_top n))

/-- The n-dimensional Hausdorff measure of the Euclidean unit ball is exactly 2^n. -/
theorem ball_hausdorff_exact (n : ℕ) [Nonempty (Fin n)] :
    μH[(n:ℝ)] (ball (0 : BVSpace n) 1) = (2 : ℝ≥0∞)^n :=
  le_antisymm (ball_hausdorff_upper n) (ball_hausdorff_lower n)

/-- The Haar calibration and the explicit gamma expression agree in every
positive surface dimension. -/
theorem surface_factor_eq (n : ℕ) [Nonempty (Fin n)] :
    surfaceFactor n = ENNReal.ofReal
      (Real.pi ^ ((n:ℝ)/2) / (Real.Gamma ((n:ℝ)/2 + 1) * 2 ^ n)) := by
  have h : Real.pi ^ ((n:ℝ)/2) = Real.sqrt Real.pi ^ n := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast Real.pi_pos.le]
    congr 1
    ring
  rw [surfaceFactor,ball_hausdorff_exact,unitVolume,EuclideanSpace.volume_ball,h,
    ← div_div]
  simp only [Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul]
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^n),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]

end PTZ.R136
