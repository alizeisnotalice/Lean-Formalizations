module
public import Gap.Core.Heat.Comparison

/-! # Strict positivity survives the entrance limit at infinite degree -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat
variable {n J N : ℕ} {F : ℕ → ℝ} {a t c : ℝ}

def line (n J N : ℕ) (a c t : ℝ) : ℝ := c * (t - a - (n:ℝ)/J + (n:ℝ)/N)

theorem line_deriv (n J N : ℕ) (a c t : ℝ) : HasDerivAt (line n J N a c) c t := by
  simpa only [mul_one] using!
    ((((hasDerivAt_id' t).sub_const a).sub_const ((n:ℝ)/J)).add_const ((n:ℝ)/N)).const_mul c

theorem line_step (hn : 0 < n) (hj : 0 < N) (hc : 0 < c) (a t : ℝ) (J : ℕ) :
    c ≤ rate n (N+1) * (line n J N a c t - line n J (N+1) a c t) := by
  have he : line n J N a c t - line n J (N+1) a c t =
      c * ((n:ℝ)/N - (n:ℝ)/(N+1 : ℕ)) := by unfold line; ring
  rw [he,rate]
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem line_lower (hn : 0 < n) (hf : ∀ j, 0 ≤ F j) (hj : 0 < J) (hc : 0 < c)
    (ha : 0 < a) (hbase : ∀ x ∈ Icc a t, line n J J a c x ≤ evolve n J F x)
    (hN : J ≤ N) : ∀ x ∈ Icc a t, line n J N a c x ≤ evolve n N F x := by
  induction N, hN using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    intro x hx
    have hL : Continuous (line n J (m+1) a c) :=
      continuous_iff_continuousAt.mpr fun x => (line_deriv _ _ _ _ _ x).continuousAt
    refine sub_nonneg.mp (lower_barrier (f := fun u => evolve n (m+1) F u - line n J (m+1) a c u)
      hx.1 ((evolve_continuous hn _ _).sub hL).continuousOn ?_ ?_)
    · have hi : (n:ℝ)/(m+1 : ℕ) ≤ (n:ℝ)/J := div_le_div_of_nonneg_left
        (by positivity) (by positivity) (by exact_mod_cast hm.trans (Nat.le_succ m))
      refine sub_nonneg.mpr (le_trans ?_ (evolve_nonneg hn hf _ ha.le))
      rw [line, sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith only [hi])
    · intro y hy hneg
      refine ⟨_, (evolve_forward hn m F y).sub (line_deriv _ _ _ _ _ y), sub_pos.mpr ?_⟩
      apply (line_step hn (hj.trans_le hm) hc a y J).trans_lt
      apply mul_lt_mul_of_pos_left _ (rate_pos hn (Nat.succ_pos m))
      linarith only [ih y ⟨hy.1.le,hy.2.trans hx.2⟩,hneg]

theorem eventually_uniform_positive (hn : 0 < n) (hf : ∀ j, 0 ≤ F j) (hf0 : 0 < F 0)
    (ht : 0 < t) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ N in atTop, b ≤ evolve n N F t := by
  let a := t/2
  have ha : 0 < a := half_pos ht
  have ha' : a < t := half_lt_self ht
  obtain ⟨J,hJ⟩ := exists_nat_gt ((n:ℝ)/(t-a))
  have hja : (0:ℝ) < J := lt_trans (div_pos (by positivity) (sub_pos.mpr ha')) hJ
  have hj : 0 < J := by exact_mod_cast hja
  have hsmall : (n:ℝ)/J < t-a := by
    rw [div_lt_iff₀ hja, mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr ha')).mp hJ
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha'.le)
    (evolve_continuous hn J F).continuousOn
  let c := evolve n J F x / (t-a)
  have hc : 0 < c := div_pos (evolve_positive hn hf hf0 _ (ha.trans_le hx.1)) (sub_pos.mpr ha')
  have hbase (y : ℝ) (hy : y ∈ Icc a t) : line n J J a c y ≤ evolve n J F y := by
    rw [line, sub_add_cancel]
    refine le_trans ?_ (hmin hy)
    calc
      _ ≤ c * (t-a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 _) hc.le
      _ = _ := div_mul_cancel₀ _ (sub_pos.mpr ha').ne'
  refine ⟨c * (t-a-(n:ℝ)/J), mul_pos hc (sub_pos.mpr hsmall), ?_⟩
  filter_upwards [eventually_ge_atTop J] with N hN
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hc.le)
    (line_lower hn hf hj hc ha hbase hN t (right_mem_Icc.mpr ha'.le))

end YauGap.Heat
