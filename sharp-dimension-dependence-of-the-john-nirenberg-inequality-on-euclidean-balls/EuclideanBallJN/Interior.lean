module

public import EuclideanBallJN.Iteration

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal
open Real

namespace EuclideanBallJN

variable {d : ℕ} {s : Domain} {p : Moment} {Q B : Ball d} {f : Point d → ℝ}
open Filter Topology
open scoped Real

variable {x y z : Point d} {t T r : ℝ} {E F : Set (Point d)}

theorem OscOn.neg (hf : OscOn Q f) : OscOn Q (fun y => -f y) := by
  intro B hb
  obtain ⟨hi,ho⟩ := hf B hb
  refine ⟨hi.neg, ?_⟩
  have hmean : mean B (fun y => -f y) = -mean B f := by
    rw [mean_eq, mean_eq, integral_neg, neg_div]
  simp only [osc, hmean, neg_sub_neg, abs_sub_comm (mean B f)]
  exact ho

def NearMedian (T : ℝ) (x : Point d) (f : Point d → ℝ) (a : ℝ) : Prop :=
  heat T x {y | a < f y} ≤ 1/2 ∧ heat T x {y | f y < a - 1} ≤ 1/2

theorem median_exists (hT : 0 < T) (x : Point d) (hm : Measurable f)
    (hb : ∃ M, ∀ y, |f y| ≤ M) : ∃ a, NearMedian T x f a := by
  obtain ⟨M,hM⟩ := hb
  let S := {a : ℝ | heat T x {y | a < f y} ≤ 1/2}
  have hs : M ∈ S := by
    have he : {y | M < f y} = ∅ := eq_empty_of_forall_notMem fun y h =>
      (not_lt_of_ge ((le_abs_self _).trans (hM y))) h
    simp [S, he, heat]
  have hb' : BddBelow S := by
    refine ⟨-M, fun b h => ?_⟩
    by_contra! hn
    have he : {y | b < f y} = univ := eq_univ_of_forall fun y => hn.trans_le (abs_le.mp (hM y)).1
    change heat T x {y | b < f y} ≤ 1/2 at h
    rw [he, heat_univ hT] at h
    norm_num at h
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨M,hs⟩)
    (show sInf S < sInf S + 1 by linarith)
  refine ⟨a,ha,?_⟩
  have h0 : 1/2 < heat T x {y | a - 1 < f y} := by
    by_contra! h
    have hl := csInf_le hb' (show a-1 ∈ S from h)
    linarith
  have h1 := heat_compl hT x (measurableSet_lt (measurable_const (a := a-1)) hm)
  refine (heat_mono hT x (F := {y | a-1 < f y}ᶜ)
    (fun y hy => not_lt_of_ge (le_of_lt (show f y < a-1 from hy)))).trans ?_
  linarith

theorem core_levels (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024) {a : ℝ} (ha : NearMedian T Q.center f a)
    (j : ℕ) : heat T Q.center (core Q ∩ {y | 1 + 512*j < |f y - a|}) ≤
      2 * (1/2:ℝ)^j := by
  have hi := heat_levels hd hf hm hT hscale (a := a)
    ((heat_mono hT Q.center inter_subset_right).trans ha.1) j
  have h0 : above Q (fun y => -f y) (1-a) ⊆ {y | f y < a-1} := by
    intro y hy
    have h' : 1-a < -f y := hy.2
    show f y < a-1
    linarith
  have hl := heat_levels hd hf.neg hm.neg hT hscale
    ((heat_mono hT Q.center h0).trans ha.2) j
  rw [two_mul]
  refine le_trans (heat_cover hT Q.center
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm))
    (measurableSet_closedBall.inter (measurableSet_lt measurable_const hm.neg)) ?_) (add_le_add hi hl)
  intro y hy
  rcases lt_abs.mp (show 1+512*j < |f y - a| from hy.2) with h|h
  · exact Or.inl ⟨hy.1, show a + 512*j < f y by linarith⟩
  · exact Or.inr ⟨hy.1, show 1-a + 512*j < -f y by linarith⟩

theorem exp_scale {u : ℝ} {j : ℕ} (h : u ≤ 1 + 512*(j+1:ℝ)) :
    2 * (1/2:ℝ)^j ≤ 8 * exp (-u/1024) := by
  have he : (1/2:ℝ)^j = exp (-(j:ℝ) * log 2) := by
    rw [neg_mul, exp_neg, exp_nat_mul, exp_log (by norm_num), one_div, inv_pow]
  rw [he, show (8:ℝ) = 2*exp (2*log 2) by
    rw [two_mul (log 2), exp_add, exp_log (by norm_num)]; norm_num, mul_assoc, ← exp_add]
  have h1 := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α := ℝ) j)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [half_le_log_two])) (by norm_num)

theorem core_tail (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024) {a : ℝ} (ha : NearMedian T Q.center f a)
    (u : ℝ) : heat T Q.center (core Q ∩ {y | u < |f y - a|}) ≤ 8 * exp (-u/1024) := by
  rcases le_total u 1 with hu|hu
  · exact (heat_le_one hT _ _).trans ((show (1:ℝ) ≤ 2*(1/2)^0 by norm_num).trans
      (exp_scale (by norm_num; linarith)))
  let j := ⌊(u-1)/512⌋₊
  have hj : (j:ℝ) ≤ (u-1)/512 := Nat.floor_le (by linarith)
  have hj' : (u-1)/512 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  refine le_trans (heat_mono hT _ ?_)
    ((core_levels hd hf hm hT hscale ha j).trans (exp_scale (by linarith)))
  exact fun y hy => ⟨hy.1, lt_of_le_of_lt (by linarith : 1+512*(j:ℝ) ≤ u) hy.2⟩

theorem median_concentration (hd : 16 ≤ d) (hf : OscOn Q f) (hm : Measurable f)
    (hT : 0 < T) (hscale : d*T ≤ Q.radius^2/1024) {a : ℝ} (ha : NearMedian T Q.center f a) :
    heat T Q.center {y | 4097 < |f y - a|} ≤ 1/32 := by
  let E := {y | 4097 < |f y - a|}
  have h1 := core_levels hd hf hm hT hscale ha 8
  norm_num at h1
  have h2 := heat_outside hT Q.center (show 0 < Q.radius/8 by linarith [Q.pos])
  have h3 : exp (d - (Q.radius/8)^2/(2*T)) ≤ 1/64 := by
    have hd' : (16:ℝ) ≤ d := by exact_mod_cast hd
    have h' : 8*(d:ℝ) ≤ (Q.radius/8)^2/(2*T) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [← neg_sub, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [add_one_le_exp ((Q.radius/8)^2/(2*T)-d)])
  have hm' : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop : Measurable fun y => |f y - a|)
  have h4 : E ⊆ core Q ∩ E ∪ (ball Q.center (Q.radius/8))ᶜ := by
    intro y hy
    by_cases h : y ∈ ball Q.center (Q.radius/8)
    · exact Or.inl ⟨ball_subset_closedBall h,hy⟩
    · exact Or.inr h
  refine (heat_cover hT _ (measurableSet_closedBall.inter hm') measurableSet_ball.compl h4).trans ?_
  unfold E
  unfold core at h1
  linarith only [h1,h2,h3]

end EuclideanBallJN
