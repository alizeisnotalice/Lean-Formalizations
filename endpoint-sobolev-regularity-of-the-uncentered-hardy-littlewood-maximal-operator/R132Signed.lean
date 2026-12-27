module

public import Mathlib
public import R132Data

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff ENNReal Classical
namespace PTZ.R132
variable {d : ℕ}

set_option maxHeartbeats 2400000

/-- For one error measure, cancellation permits subtracting the test value at
a point of its carrier. The estimate remains valid for singular measures. -/
lemma piece_test {β : Signed d} {s h A L : ℝ} (hs : 0 < s) (hβ : Piece s h β)
    {T : Space d → ℝ} (hm : Measurable T) (hb : ∀ x, |T x| ≤ A)
    (hc : ∀ x y, |T x - T y| ≤ L * Real.sqrt (dist x y / s)) (hL : 0 ≤ L) :
    -(max A (L * Real.sqrt (2 * Real.sqrt d)) * (Real.sqrt h * β.variation.real univ))
      ≤ ∫ᵛ x, T x ∂•β := by
  letI : IsFiniteMeasure β.variation := ⟨hβ.1⟩
  let C := max A (L * Real.sqrt (2 * Real.sqrt d))
  have hC : 0 ≤ C := (mul_nonneg hL (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  have hbound (f : Space d → ℝ) (hf : ∀ᵐ x ∂β.variation, ‖f x‖ ≤ C * Real.sqrt h) :
      -(C * (Real.sqrt h * β.variation.real univ)) ≤ ∫ᵛ x, f x ∂•β := by
    let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    have hu := VectorMeasure.norm_integral_le_of_norm_le_const (μ := β) (B := M) hf
    rw [Real.norm_eq_abs] at hu
    rw [← mul_assoc]
    exact (abs_le.mp (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (mul_nonneg hC (Real.sqrt_nonneg _))
        (show ‖M‖ ≤ 1 from ContinuousLinearMap.opNorm_lsmul_le)) ENNReal.toReal_nonneg))).1
  rcases hβ.2.2.1.eq_or_lt with he|hl
  · subst h
    apply hbound
    filter_upwards with x
    rw [Real.norm_eq_abs,Real.sqrt_one,mul_one]
    exact (hb x).trans (le_max_left _ _)
  obtain ⟨hz,K,_,hk,hdiam⟩ := hβ.2.2.2 hl
  have hmem : ∀ᵐ x ∂β.variation, x ∈ K := hk
  rcases K.eq_empty_or_nonempty with he|⟨y,hy⟩
  · apply hbound
    filter_upwards [hmem] with x hx
    simp [he] at hx
  have hi : Integrable T β.variation :=
    (integrable_const A).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)
  have H := hbound (fun x => T x - T y) (by
    filter_upwards [hmem] with x hx
    rw [Real.norm_eq_abs]
    apply (hc x y).trans
    have hdist : dist x y / s ≤ 2 * Real.sqrt d * h := by
      rw [div_le_iff₀ hs,dist_eq_norm]
      exact (hdiam x hx y hy).trans_eq (by ring)
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) hL).trans
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.sqrt (d:ℝ)),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  rw [VectorMeasure.integral_fun_sub hi (integrable_const (T y)),
    VectorMeasure.integral_const,hz,map_zero,sub_zero] at H
  exact H

/-- A measure inequality on subsets of Ω can be integrated against a nonnegative
simple function vanishing outside Ω. -/
lemma errors_simple {L : List (ℝ × Signed d)} {Ω : Set (Space d)} {f : Space d → ℝ}
    (hi : Integrable f volume) (hfin : ∀ e ∈ L, e.2.variation univ < ⊤)
    (h : ∀ A : Set (Space d), MeasurableSet A → A ⊆ Ω →
      (L.map (fun e => e.2 A)).sum ≤ ∫ x in A, f x)
    (a : SimpleFunc (Space d) ℝ) (ha : ∀ x, 0 ≤ a x) (hs : Function.support a ⊆ Ω) :
    (L.map (fun e => ∫ᵛ x, a x ∂•e.2)).sum ≤ ∫ x, f x * a x := by
  let U (r : ℝ) := a ⁻¹' {r}
  have hm (r : ℝ) : MeasurableSet (U r) := a.measurableSet_fiber r
  let t (r : ℝ) := (U r).indicator (fun _ => r)
  have he (x : Space d) : a x = ∑ r ∈ a.range, t r x := by
    rw [Finset.sum_eq_single_of_mem (a x) (a.mem_range_self x)]
    · exact (indicator_of_mem (show x ∈ U (a x) from rfl) _).symm
    · intro r _ hr
      exact indicator_of_notMem (show x ∉ U r from Ne.symm hr) _
  have hleft (l : List (ℝ × Signed d)) (hl : ∀ e ∈ l, e.2.variation univ < ⊤) :
      (l.map (fun e => ∫ᵛ x, a x ∂•e.2)).sum =
        ∑ r ∈ a.range, r * (l.map (fun e => e.2 (U r))).sum := by
    induction l with
    | nil => simp
    | cons e l ih =>
      letI : IsFiniteMeasure e.2.variation := ⟨hl e (by simp)⟩
      have ht (r : ℝ) (_ : r ∈ a.range) : e.2.Integrable (t r) :=
        (integrable_const r).indicator (hm r)
      simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib]
      rw [ih (fun b hb => hl b (by simp [hb]))]
      congr 1
      simp_rw [he]
      rw [VectorMeasure.integral_finsetSum _ ht]
      apply Finset.sum_congr rfl
      intro r _
      rw [show t r = (U r).indicator (fun _ => r) from rfl,
        VectorMeasure.integral_indicator_const r (hm r)]
      rfl
  have hright (x : Space d) : f x * a x =
      ∑ r ∈ a.range, (U r).indicator (fun y => r * f y) x := by
    rw [he x,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases hx : x ∈ U r <;> simp [t,hx,mul_comm]
  rw [hleft L hfin]
  simp_rw [hright]
  rw [integral_finsetSum _ (fun r _ => (hi.const_mul r).indicator (hm r))]
  apply Finset.sum_le_sum
  intro r hr
  rw [integral_indicator (hm r),integral_const_mul]
  by_cases hz : r = 0
  · simp [hz]
  obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp hr
  exact mul_le_mul_of_nonneg_left (h _ (hm r) (fun y hy => hs
    (show a y ≠ 0 by rw [show a y = r from hy]; exact hz))) (hx ▸ ha x)

/-- The same inequality holds for bounded measurable tests by separate dominated
convergence for the Lebesgue density and for each finite vector measure. -/
lemma errors_weighted {L : List (ℝ × Signed d)} {Ω : Set (Space d)} {f : Space d → ℝ}
    (hi : Integrable f volume) (hfin : ∀ e ∈ L, e.2.variation univ < ⊤)
    (h : ∀ A : Set (Space d), MeasurableSet A → A ⊆ Ω →
      (L.map (fun e => e.2 A)).sum ≤ ∫ x in A, f x)
    {T : Space d → ℝ} {B : ℝ} (hT : Measurable T) (hn : ∀ x, 0 ≤ T x)
    (hb : ∀ x, |T x| ≤ B) (hs : Function.support T ⊆ Ω) :
    (L.map (fun e => ∫ᵛ x, T x ∂•e.2)).sum ≤ ∫ x, f x * T x := by
  have hz : (0:ℝ) ∈ Ici 0 := le_rfl
  let a := SimpleFunc.approxOn T hT (Ici 0) 0 hz
  have ht (x : Space d) : Tendsto (fun n => a n x) atTop (𝓝 (T x)) :=
    SimpleFunc.tendsto_approxOn hT hz (subset_closure (hn x))
  have hu (n : ℕ) (x : Space d) : ‖a n x‖ ≤ B + B :=
    (SimpleFunc.norm_approxOn_zero_le hT hz x n).trans
      (by simpa only [Real.norm_eq_abs] using add_le_add (hb x) (hb x))
  have hl (l : List (ℝ × Signed d)) (hv : ∀ e ∈ l, e.2.variation univ < ⊤) :
      Tendsto (fun n => (l.map (fun e => ∫ᵛ x, a n x ∂•e.2)).sum) atTop
        (𝓝 ((l.map (fun e => ∫ᵛ x, T x ∂•e.2)).sum)) := by
    induction l with
    | nil => simp
    | cons e l ih =>
      letI : IsFiniteMeasure e.2.variation := ⟨hv e (by simp)⟩
      simp only [List.map_cons,List.sum_cons]
      exact (VectorMeasure.tendsto_integral_of_dominated_convergence
        (μ := e.2) (B := ContinuousLinearMap.lsmul ℝ ℝ)
        (f := T) (fun _ => B+B) (fun n => (a n).measurable.aestronglyMeasurable)
        (integrable_const _) (fun n => Eventually.of_forall (hu n))
        (Eventually.of_forall ht)).add (ih (fun b h => hv b (by simp [h])))
  have hr : Tendsto (fun n => ∫ x, f x * a n x) atTop (𝓝 (∫ x, f x * T x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * (B+B))
      (fun n => hi.1.mul (a n).measurable.aestronglyMeasurable) (hi.norm.mul_const _) ?_ ?_
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hu n x) (norm_nonneg _)
    · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (ht x)
  apply le_of_tendsto_of_tendsto' (hl L hfin) hr
  intro n
  apply errors_simple hi hfin h (a n) (fun x => SimpleFunc.approxOn_mem hT hz n x)
  intro x hx
  apply hs
  intro hzero
  have := SimpleFunc.norm_approxOn_zero_le hT hz x n
  rw [hzero,norm_zero,zero_add,norm_le_zero_iff] at this
  exact hx this

/-- Hölder tests of a local one-sided decomposition are bounded below by the
square-root-weighted variation, independently of any density representation. -/
lemma decomposition_test {g : Space d → ℝ} {v : Space d} {Ω : Set (Space d)}
    {s A L : ℝ} {l : List (ℝ × Signed d)} (hs : 0 < s)
    (hi : Integrable (fun x => inner ℝ v (gradient g x)) volume) (h : Decomposes g v Ω s l)
    {T : Space d → ℝ} (hm : Measurable T) (hn : ∀ x, 0 ≤ T x)
    (hb : ∀ x, |T x| ≤ A) (hc : ∀ x y, |T x - T y| ≤ L * Real.sqrt (dist x y / s))
    (hL : 0 ≤ L) (hsupp : Function.support T ⊆ Ω) :
    -(max A (L * Real.sqrt (2 * Real.sqrt d)) *
      (l.map (fun e => Real.sqrt e.1 * e.2.variation.real univ)).sum)
      ≤ ∫ x, inner ℝ v (gradient g x) * T x := by
  refine le_trans ?_ (errors_weighted hi (fun e he => (h.1 e he).1) h.2 hm hn hb hsupp)
  have hp := h.1
  clear h
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add,neg_add_rev,add_comm (-_ : ℝ)]
    exact add_le_add (piece_test hs (hp e (by simp)) hm hb hc hL)
      (ih (fun b h => hp b (by simp [h])))

end PTZ.R132
