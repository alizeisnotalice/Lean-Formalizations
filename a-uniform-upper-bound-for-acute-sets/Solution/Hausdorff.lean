module

public import Mathlib
public import AcuteSets.BrunnMinkowski

@[expose] public section

namespace PalomarQ20

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

/-- The half-difference of the closure lies in a ball of radius half the diameter.
Brunn–Minkowski bounds the volume of the original set by that of this ball. -/
private theorem volume_le_half_diam_ball {n : ℕ} (s : Set (EuclideanSpace ℝ (Fin n)))
    (hs : ediam s ≠ ∞) :
    volume s ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (diam s / 2)) := by
  have hK := isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_iff_ediam_ne_top.mpr hs).closure
  have hsub : (1/2 : ℝ) • closure s + (1/2 : ℝ) • (-closure s) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (diam s / 2) := by
    rw [← smul_add, ← sub_eq_add_neg]
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2), ← dist_eq_norm]
    have hxy := dist_le_diam_of_mem hK.isBounded hx hy
    rw [diam_closure] at hxy
    linarith
  have hneg : volume (-closure s) = volume (closure s) := by
    have he : -closure s = (-1 : ℝ) • closure s := by ext x; simp
    rw [he, Measure.addHaar_smul, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul]
  have h := AcuteSets.BM_mul_euclidean hK.measurableSet hK.neg.measurableSet
    measurableSet_closedBall (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num) hsub
  rw [hneg, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
    show (1/2 : ℝ) + 1/2 = 1 by norm_num, ENNReal.rpow_one] at h
  exact (measure_mono subset_closure).trans h

/-- At each fixed scale, Besicovitch covers the whole set with balls of
arbitrarily small excess total volume. This also applies to nonmeasurable sets. -/
private theorem weighted_hausdorff_le {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ≥0∞) (hball : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r →
      volume (closedBall x r) = c * (2 * ENNReal.ofReal r) ^ n) :
    c * μH[(n : ℝ)] U ≤ volume U := by
  rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
  simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply,
    ENNReal.mul_iSup]
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  let p := OuterMeasure.mkMetric'.pre (fun s : Set (EuclideanSpace ℝ (Fin n)) =>
    ediam s ^ (n : ℝ)) δ
  change c * p U ≤ volume U
  obtain ⟨a, _, ha, haδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have ha' : 0 < a := ENNReal.ofReal_pos.mp ha
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨t, r, ht, _, hr, hcover, hsum⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (ENNReal.coe_ne_zero.mpr hε.ne') (fun _ => Ioo 0 (a / 2)) U (by
        intro x hx b hb
        obtain ⟨u, hu, hu'⟩ := exists_between (lt_min (half_pos ha') hb)
        exact ⟨u, ⟨hu, hu'.trans_le (min_le_left _ _)⟩, hu, hu'.trans_le (min_le_right _ _)⟩)
  calc
    c * p U ≤ c * ∑' x : t, p (closedBall x.val (r x.val)) :=
      mul_right_mono ((measure_mono hcover).trans
        (measure_biUnion_le p ht (fun x => closedBall x (r x))))
    _ = ∑' x : t, c * p (closedBall x.val (r x.val)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : t, volume (closedBall x.val (r x.val)) := by
      refine tsum_le_tsum fun x => ?_
      have hx := hr x.val x.property
      have hd : ediam (closedBall x.val (r x.val)) ≤ 2 * ENNReal.ofReal (r x.val) :=
        ediam_closedBall_le
      have hsmall : 2 * ENNReal.ofReal (r x.val) ≤ δ := by
        refine le_trans ?_ haδ.le
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith [hx.2])
      have hp : p (closedBall x.val (r x.val)) ≤ ediam (closedBall x.val (r x.val)) ^ (n : ℝ) :=
        OuterMeasure.mkMetric'.pre_le (m := fun s => ediam s ^ (n : ℝ)) (hd.trans hsmall)
      rw [ENNReal.rpow_natCast] at hp
      rw [hball _ _ hx.1.le]
      exact mul_right_mono (hp.trans (pow_le_pow_left hd n))
    _ ≤ volume U + ε := hsum

/-- Euclidean volume is diameter-based Hausdorff measure multiplied by the
volume of the Euclidean ball of diameter one. -/
theorem euclidean_area (n : ℕ) (hn : 1 ≤ n) (U : Set (EuclideanSpace ℝ (Fin n))) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞)^n) *
      μH[(n : ℝ)] U = volume U := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let c := volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 : ℝ≥0∞)^n
  have h₂ : (2 : ℝ≥0∞)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₂' : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top (by simp)
  have hc : c ≠ 0 := (ENNReal.div_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne' h₂').ne'
  have hc' : c ≠ ∞ := ENNReal.div_ne_top measure_ball_ne_top h₂
  have hball : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 ≤ r →
      volume (closedBall x r) = c * (2 * ENNReal.ofReal r) ^ n := by
    intro x r hr
    unfold c
    rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow hr, mul_pow, ← mul_assoc, ENNReal.div_mul_cancel h₂ h₂', mul_comm]
  refine le_antisymm (weighted_hausdorff_le U c hball) ?_
  have hle : c⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin n))) ≤ μH[(n : ℝ)] := by
    refine Measure.le_hausdorffMeasure _ _ 1 zero_lt_one fun s hs => ?_
    have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top hs
    change c⁻¹ * volume s ≤ ediam s ^ (n : ℝ)
    rw [ENNReal.inv_mul_le_iff hc hc', ENNReal.rpow_natCast]
    refine (volume_le_half_diam_ball s hfin).trans_eq ?_
    have he : 2 * ENNReal.ofReal (diam s / 2) = ediam s := by
      calc
        2 * ENNReal.ofReal (diam s / 2) = ENNReal.ofReal (2 * (diam s / 2)) := by
          simpa only [ENNReal.ofReal_ofNat] using
            (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2) (q := diam s / 2)).symm
        _ = ediam s := by
          rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), diam, ENNReal.ofReal_toReal hfin]
    rw [hball _ _ (div_nonneg diam_nonneg (by norm_num : (0 : ℝ) ≤ 2)), he]
  exact (ENNReal.inv_mul_le_iff hc hc').mp (Measure.le_iff'.mp hle U)

end PalomarQ20
