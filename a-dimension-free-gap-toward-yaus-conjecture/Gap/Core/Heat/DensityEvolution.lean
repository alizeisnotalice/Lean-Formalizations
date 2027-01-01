module
public import Gap.Core.Heat.Barrier
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Dimension-free bounds for stationarity-compatible initial moments -/

@[expose] public noncomputable section
open Set
namespace YauGap.Heat
variable {n : ℕ} {F : ℕ → ℝ} {t : ℝ}

theorem bar_continuous (hn : 0 < n) (j : ℕ) : ContinuousOn (bar n j) (Ici 0) :=
  fun _ hx => (bar_deriv hn j hx).continuousAt.continuousWithinAt

theorem evolve_upper (hn : 0 < n) (hu : ∀ j : ℕ, F j ≤ 1 + (j:ℝ)/n)
    (N : ℕ) (ht : 0 ≤ t) : evolve n N F t ≤ 1 + bar n N t := by
  induction N generalizing t with
  | zero => simpa using hu 0
  | succ j ih =>
    have hcon : ContinuousOn (fun x => 1 + bar n (j+1) x - evolve n (j+1) F x) (Icc 0 t) :=
      (continuousOn_const.add ((bar_continuous hn _).mono Icc_subset_Ici_self)).sub
        (evolve_continuous hn _ _).continuousOn
    apply sub_nonneg.mp
    refine lower_barrier (f := fun x => 1 + bar n (j+1) x - evolve n (j+1) F x) ht hcon ?_ ?_
    · simpa only [bar_initial, evolve_initial hn] using sub_nonneg.mpr (hu (j+1))
    · intro x hx hx'
      refine ⟨_, ((bar_deriv hn (j+1) hx.1.le).const_add 1).sub (evolve_forward hn j F x), ?_⟩
      have ht' := mul_lt_mul_of_pos_left
        (show evolve n j F x - evolve n (j+1) F x < bar n j x - bar n (j+1) x by
          linarith only [hx',ih hx.1.le]) (rate_pos hn (Nat.succ_pos j))
      linarith only [ht',bar_upper hn j hx.1.le]

def corrected (n N : ℕ) (F : ℕ → ℝ) (t : ℝ) :=
  evolve n N (jump n F) t + bar n N t / 2 * evolve n N F t

theorem corrected_continuous (hn : 0 < n) (N : ℕ) (F : ℕ → ℝ) :
    ContinuousOn (corrected n N F) (Ici 0) :=
  (evolve_continuous hn _ _).continuousOn.add (((bar_continuous hn _).div_const _).mul
    (evolve_continuous hn _ _).continuousOn)

theorem corrected_deriv (hn : 0 < n) (j : ℕ) (F : ℕ → ℝ) (ht : 0 ≤ t) :
    HasDerivAt (corrected n (j+1) F)
      (((bar n (j+1) t - bar n j t)/2 - rate n (j+1)) * corrected n (j+1) F t +
        rate n (j+1) * corrected n j F t +
        ((rate n (j+1) - bar n (j+1) t / 2) * (bar n (j+1) t - bar n j t) -
          bar n (j+1) t ^ 2) / 2 * evolve n (j+1) F t) t := by
  have hd := (evolve_forward hn j (jump n F) t).add
    (((bar_deriv hn (j+1) ht).div_const 2).mul (evolve_backward hn (j+1) F t))
  unfold corrected
  convert hd using 1
  simp only [evolve_step hn j F t]
  ring

theorem evolve_corrected_nonneg (hn : 0 < n) (hf : ∀ j, 0 ≤ F j)
    (h0 : ∀ j : ℕ, 0 ≤ jump n F j + ((j:ℝ)/n)/2 * F j)
    (N : ℕ) (ht : 0 ≤ t) : 0 ≤ corrected n N F t := by
  induction N generalizing t with
  | zero => simp [corrected]
  | succ j ih =>
    refine lower_barrier ht ((corrected_continuous hn (j+1) F).mono Icc_subset_Ici_self) ?_ ?_
    · simpa only [corrected,bar_initial,evolve_initial hn] using h0 (j+1)
    · intro x hx hx'
      refine ⟨_,corrected_deriv hn j F hx.1.le, ?_⟩
      have hneg : (bar n (j+1) x - bar n j x)/2 - rate n (j+1) < 0 := by
        linarith only [bar_lt_rate hn j hx.1.le, bar_nonneg n j hx.1.le,
          rate_pos hn (Nat.succ_pos j)]
      exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg hneg hx')
          (mul_nonneg (rate_nonneg _ _) (ih hx.1.le)))
        (mul_nonneg (div_nonneg (sub_nonneg.mpr (bar_inequality hn j hx.1.le)) (by norm_num))
          (evolve_nonneg hn hf _ hx.1.le))

theorem evolve_sqrt_mono (hn : 0 < n) (hf : ∀ j, 0 ≤ F j)
    (h0 : ∀ j : ℕ, 0 ≤ jump n F j + ((j:ℝ)/n)/2 * F j) (N : ℕ) :
    MonotoneOn (fun t => Real.sqrt t * evolve n N F t) (Ioi 0) := by
  have hd (x : ℝ) (hx : 0 < x) := (Real.hasDerivAt_sqrt hx.ne').fun_mul (evolve_backward hn N F x)
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact (Real.continuous_sqrt.mul (evolve_continuous hn N F)).continuousOn
  · rintro x hx
    exact (hd x (by simpa using hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using hx
    rw [(hd x hx').deriv]
    have he := evolve_corrected_nonneg hn hf h0 N hx'.le
    have hb := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (bar_le_time hn N hx') (by norm_num : (0:ℝ) ≤ 2)) (evolve_nonneg hn hf N hx'.le)
    unfold corrected at he
    have hnon : 0 ≤ evolve n N (jump n F) x + 1 / x / 2 * evolve n N F x := by
      linarith only [he,hb]
    have hrec : Real.sqrt x * (1 / x / 2) = 1 / (2 * Real.sqrt x) := by
      have hsp := Real.sqrt_pos.mpr hx'
      field_simp
      rw [Real.sq_sqrt hx'.le]
    rw [← hrec, mul_assoc, ← mul_add, add_comm]
    exact mul_nonneg (Real.sqrt_nonneg _) hnon

theorem evolve_density_bound (hn : 0 < n) (hf : ∀ j, 0 ≤ F j)
    (h0 : ∀ j : ℕ, 0 ≤ jump n F j + ((j:ℝ)/n)/2 * F j)
    (hu : ∀ j : ℕ, F j ≤ 1 + (j:ℝ)/n) (N : ℕ) (ht : 0 < t) (h2 : t ≤ 2) :
    evolve n N F t ≤ 3 / Real.sqrt t := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr ht), mul_comm]
  rcases le_total t 1 with ht1|ht1
  · refine (evolve_sqrt_mono hn hf h0 N (mem_Ioi.mpr ht) (mem_Ioi.mpr zero_lt_one) ht1).trans ?_
    simp only [Real.sqrt_one, one_mul]
    linarith only [evolve_upper hn hu N (show (0:ℝ) ≤ 1 by norm_num),
      bar_le_time hn N (show (0:ℝ) < 1 by norm_num)]
  · have hs : Real.sqrt t ≤ 3/2 := by nlinarith [Real.sq_sqrt ht.le]
    have hu' : evolve n N F t ≤ 2 := by
      linarith only [evolve_upper hn hu N ht.le, bar_le_time hn N ht,
        (div_le_one ht).mpr ht1]
    exact (mul_le_mul hs hu' (evolve_nonneg hn hf N ht.le) (by norm_num)).trans (by norm_num)

end YauGap.Heat
