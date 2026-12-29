module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The truncated-log charging and surviving-row estimates for the time
deletion lemma. The grid and level hypotheses identify the geometric input. -/

open MeasureTheory Set
open scoped Classical ENNReal

namespace R532

/-- Each marked interval of levels costs one unit of potential. If no
consecutive step belongs to more than M intervals, the charge is at most M
times the total oscillation of the potential. -/
theorem deletion_charge_le
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {N M : ℕ}
    {fine coarse : ι → ℕ} {P : ℕ → ℝ} (hmono : Monotone P)
    (hlevel : ∀ i ∈ s, fine i ≤ coarse i ∧ coarse i ≤ N)
    (hoverlap : ∀ n < N,
      ((s.filter fun i => fine i ≤ n ∧ n < coarse i).card) ≤ M)
    (hdrop : ∀ i ∈ s, 1 ≤ P (coarse i) - P (fine i)) :
    (s.card : ℝ) ≤ M * (P N - P 0) := by
  classical
  have htel (n : ℕ) :
      (∑ k ∈ Finset.range n, (P (k+1) - P k)) = P n - P 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hinterval (i : ι) (hi : i ∈ s) :
      (∑ n ∈ (Finset.range N).filter (fun n => fine i ≤ n ∧ n < coarse i),
        (P (n+1) - P n)) = P (coarse i) - P (fine i) := by
    have hset : (Finset.range N).filter (fun n => fine i ≤ n ∧ n < coarse i) =
        Finset.Ico (fine i) (coarse i) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      exact ⟨And.right, fun h => ⟨h.2.trans_le (hlevel i hi).2, h⟩⟩
    rw [hset, Finset.sum_Ico_eq_sub _ (hlevel i hi).1, htel, htel]
    ring
  calc
    (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, (P (coarse i) - P (fine i)) := Finset.sum_le_sum hdrop
    _ = ∑ n ∈ Finset.range N, (((s.filter fun i =>
        fine i ≤ n ∧ n < coarse i).card : ℝ) * (P (n+1) - P n)) := by
      calc
        (∑ i ∈ s, (P (coarse i) - P (fine i))) =
            ∑ i ∈ s, ∑ n ∈ (Finset.range N).filter
              (fun n => fine i ≤ n ∧ n < coarse i), (P (n+1) - P n) :=
          Finset.sum_congr rfl (fun i hi => (hinterval i hi).symm)
        _ = ∑ n ∈ Finset.range N, (((s.filter fun i =>
            fine i ≤ n ∧ n < coarse i).card : ℝ) * (P (n+1) - P n)) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro n _
          rw [← Finset.sum_filter]
          simp <;> ring
    _ ≤ ∑ n ∈ Finset.range N, (M : ℝ) * (P (n+1) - P n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hM : ((s.filter fun i => fine i ≤ n ∧ n < coarse i).card : ℝ) ≤ M :=
        Nat.cast_le.mpr (hoverlap n (Finset.mem_range.mp hn))
      exact mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr (hmono (Nat.le_succ n)))
    _ = M * (P N - P 0) := by rw [← Finset.mul_sum, htel]

/-- A coarse cell with mass at least δ and a fine cell with at most half
that mass costs one unit of the truncated base-two logarithmic potential. -/
theorem deletion_card_le
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {N M : ℕ}
    {fine coarse : ι → ℕ} {mass : ℕ → ℝ} (hmono : Monotone mass)
    (hmass₁ : ∀ n, mass n ≤ 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hlevel : ∀ i ∈ s, fine i ≤ coarse i ∧ coarse i ≤ N)
    (hoverlap : ∀ n < N,
      ((s.filter fun i => fine i ≤ n ∧ n < coarse i).card) ≤ M) :
    ((s.filter fun i => δ ≤ mass (coarse i) ∧
      2 * mass (fine i) ≤ mass (coarse i)).card : ℝ)
      ≤ M * (Real.log (2 / δ) / Real.log 2) := by
  classical
  let D := s.filter fun i => δ ≤ mass (coarse i) ∧ 2 * mass (fine i) ≤ mass (coarse i)
  let P : ℕ → ℝ := fun n => Real.log (max (mass n) (δ/2)) / Real.log 2
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos (n : ℕ) : 0 < max (mass n) (δ/2) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hP : Monotone P := by
    intro n m hnm
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (hpos _) (max_le_max (hmono hnm) le_rfl)) hlog₂.le
  have hosc : P N - P 0 ≤ Real.log (2 / δ) / Real.log 2 := by
    have htop : Real.log (max (mass N) (δ/2)) ≤ Real.log 1 :=
      Real.log_le_log (hpos _) (max_le (hmass₁ N) (by linarith))
    have hbot : Real.log (δ/2) ≤ Real.log (max (mass 0) (δ/2)) :=
      Real.log_le_log (by positivity) (le_max_right _ _)
    dsimp [P]
    rw [← sub_div, Real.log_div (by norm_num) hδ₀.ne']
    rw [Real.log_div hδ₀.ne' (by norm_num)] at hbot
    rw [Real.log_one] at htop
    exact div_le_div_of_nonneg_right (by linarith) hlog₂.le
  have hdrop (i) (hi : i ∈ D) : 1 ≤ P (coarse i) - P (fine i) := by
    obtain ⟨hcoarse, hfine⟩ := (Finset.mem_filter.mp hi).2
    have hcoarse₀ : 0 < mass (coarse i) := hδ₀.trans_le hcoarse
    have hle : max (mass (fine i)) (δ/2) ≤ mass (coarse i)/2 :=
      max_le (by linarith) (by linarith)
    have hlog := Real.log_le_log (hpos (fine i)) hle
    dsimp [P]
    rw [max_eq_left (show δ/2 ≤ mass (coarse i) by linarith), ← sub_div]
    apply (le_div_iff₀ hlog₂).2
    rw [Real.log_div hcoarse₀.ne' (by norm_num)] at hlog
    linarith
  have hcharge := deletion_charge_le D hP
    (fun i hi => hlevel i (Finset.mem_filter.mp hi).1)
    (fun n hn => (Finset.card_le_card (show D.filter (fun i => fine i ≤ n ∧ n < coarse i)
        ⊆ s.filter (fun i => fine i ≤ n ∧ n < coarse i) from
      fun i hi => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩)).trans
      (hoverlap n hn)) hdrop
  exact hcharge.trans (mul_le_mul_of_nonneg_left hosc (Nat.cast_nonneg M))

/-- Integrating the pointwise deletion count controls the total removed
probability. The same sets and the same counting bound may be used for
every finite subfamily. -/
theorem sum_deleted_mass_le
    {X ι : Type*} [MeasurableSpace X] [DecidableEq ι]
    {ν : Measure X} [IsProbabilityMeasure ν] (s : Finset ι)
    {D : ι → Set X} (hD : ∀ i ∈ s, MeasurableSet (D i)) {B : ℝ}
    (hcount : ∀ x, ((s.filter fun i => x ∈ D i).card : ℝ) ≤ B) :
    (∑ i ∈ s, ν (D i)) ≤ ENNReal.ofReal B := by
  classical
  let f : ι → X → ℝ≥0∞ := fun i => (D i).indicator 1
  have hf : ∀ i ∈ s, Measurable (f i) :=
    fun i hi => measurable_const.indicator (hD i hi)
  calc
    (∑ i ∈ s, ν (D i)) = ∑ i ∈ s, ∫⁻ x, f i x ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (lintegral_indicator_one (hD i hi)).symm
    _ = ∫⁻ x, ∑ i ∈ s, f i x ∂ν := (lintegral_finsetSum s hf).symm
    _ ≤ ∫⁻ _x, ENNReal.ofReal B ∂ν := by
      apply lintegral_mono
      intro x
      have heq : (∑ i ∈ s, f i x) = ((s.filter fun i => x ∈ D i).card : ℝ≥0∞) := by
        calc
          _ = ∑ i ∈ s.filter (fun i=>x∈D i), (1:ℝ≥0∞) := by
            rw[Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _
            simp [f, indicator_apply]
          _ = _ := by simp
      change (∑ i∈s,f i x)≤ENNReal.ofReal B
      rw [heq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hcount x)
    _ = ENNReal.ofReal B := by simp [lintegral_const]

/-- In the heavy coarse cell, the two surviving fine cells must coincide.
Thus the surviving middle row is bounded by δ using whichever coarse grid
covers the row. All sets are measured against the normalized time measure. -/
theorem surviving_row_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {radius lower δ : ℝ} (hδ : 0 < δ)
    {coarse fine : Bool → ℝ → Set ℝ}
    (hcover : ∀ x, ∃ g, {y | |y - x| ≤ radius} ⊆ coarse g x)
    (hsame : ∀ g x y, y ∈ coarse g x → coarse g y = coarse g x)
    (hsub : ∀ g x, fine g x ⊆ coarse g x)
    (hfmeas : ∀ g x, MeasurableSet (fine g x))
    (hfd : ∀ g x y, fine g x = fine g y ∨ Disjoint (fine g x) (fine g y))
    (hdiam : ∀ g x y, fine g x = fine g y → |y-x| < lower)
    {x : ℝ}
    (hx : ∀ g, δ ≤ (ν (coarse g x)).toReal →
      (ν (coarse g x)).toReal < 2 * (ν (fine g x)).toReal) :
    ν {y | lower ≤ |y - x| ∧ |y - x| ≤ radius ∧
        ∀ g, δ ≤ (ν (coarse g y)).toReal →
          (ν (coarse g y)).toReal < 2 * (ν (fine g y)).toReal}
      ≤ ENNReal.ofReal δ := by
  obtain ⟨g, hg⟩ := hcover x
  by_cases hlight : (ν (coarse g x)).toReal ≤ δ
  · have hSub : {y | lower ≤ |y - x| ∧ |y - x| ≤ radius ∧
          ∀ g, δ ≤ (ν (coarse g y)).toReal →
            (ν (coarse g y)).toReal < 2 * (ν (fine g y)).toReal} ⊆ coarse g x:=fun y hy=>hg hy.2.1
    apply le_trans (measure_mono hSub)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (coarse g x))]
    exact ENNReal.ofReal_le_ofReal hlight
  · have hheavy := (not_le.mp hlight).le
    have hempty : {y | lower ≤ |y - x| ∧ |y - x| ≤ radius ∧
        ∀ g, δ ≤ (ν (coarse g y)).toReal →
          (ν (coarse g y)).toReal < 2 * (ν (fine g y)).toReal} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hcoarse := hsame g x y (hg hy.2.1)
      have hy' := hy.2.2 g (by rw [hcoarse]; exact hheavy)
      rw [hcoarse] at hy'
      rcases hfd g x y with h | h
      · exact (not_lt_of_ge hy.1) (hdiam g x y h)
      · have hle := measure_mono (μ := ν)
          (union_subset (hsub g x) (by simpa only [hcoarse] using hsub g y))
        rw [measure_union' h (hfmeas g x)] at hle
        have hle' := ENNReal.toReal_mono (measure_ne_top ν (coarse g x)) hle
        rw [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at hle'
        linarith [hx g hheavy]
    rw [hempty, measure_empty]
    exact bot_le

end R532
