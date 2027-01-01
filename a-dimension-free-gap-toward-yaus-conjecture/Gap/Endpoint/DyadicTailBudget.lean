module

public import Gap.Endpoint.RetainedBands
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Finset

/-- Sum of the dyadic shift weights over any finite list of shifts above
the fixed separation. -/
theorem finite_dyadic_shift_weight (D : Finset ℕ) (m : ℕ) (hD : ∀ d ∈ D, m ≤ d) :
    (∑ d ∈ D, (1/2 : ℝ)^d) ≤ 2*(1/2 : ℝ)^m := by
  let N := D.sup id+1
  have hsub : D ⊆ Ico m N := fun d hd => mem_Ico.mpr ⟨hD d hd,Nat.lt_succ_of_le (le_sup (f := id) hd)⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
    ((geom_sum_Ico_le_of_lt_one (x := (1/2:ℝ)) (m := m) (n := N) (by norm_num) (by norm_num)).trans_eq (by ring))

/-- Uniform dyadic tail estimate underlying (10.5). The cardinality of the
retained labels or of the tail shifts does not occur. -/
theorem finite_dyadic_tail_square_le (I D : Finset ℕ) (m : ℕ)
    (hD : ∀ d ∈ D, m ≤ d) (F : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ J : Finset ℕ, (∑ j ∈ J, (F j)^2) ≤ B) :
    (∑ i ∈ I, (∑ d ∈ D, (1/2 : ℝ)^d * F (i+d))^2) ≤
      (2*(1/2 : ℝ)^m)^2 * B := by
  let K (d : ℕ) := (1/2 : ℝ)^d
  let C := ∑ d ∈ D, K d
  have hK (d : ℕ) : 0 ≤ K d := by unfold K; positivity
  have hC : 0 ≤ C := sum_nonneg fun d _ => hK d
  have hC' := finite_dyadic_shift_weight D m hD
  have hRow (i : ℕ) :
      (∑ d ∈ D, K d * F (i+d))^2 ≤ C*(∑ d ∈ D, K d*(F (i+d))^2) := by
    have hb := sum_mul_sq_le_sq_mul_sq D (fun d => Real.sqrt (K d))
      (fun d => Real.sqrt (K d) * F (i+d))
    have hs (d : ℕ) : Real.sqrt (K d) * (Real.sqrt (K d) * F (i+d)) = K d*F (i+d) := by
      rw [← mul_assoc,← pow_two,Real.sq_sqrt (hK d)]
    simpa only [hs,mul_pow,Real.sq_sqrt (hK _)] using (show
         (∑ d ∈ D, Real.sqrt (K d) * (Real.sqrt (K d) * F (i+d)))^2 ≤
           (∑ d ∈ D, (Real.sqrt (K d))^2)*(∑ d ∈ D, (Real.sqrt (K d) * F (i+d))^2) by
      simpa only [← pow_two] using hb)
  have hCol (d : ℕ) : (∑ i ∈ I, (F (i+d))^2) ≤ B := by
    let e : ℕ ↪ ℕ := ⟨(fun i => i+d),fun _ _ h => Nat.add_right_cancel h⟩
    have h := hF (I.map e)
    rw [sum_map] at h
    exact h
  change (∑ i ∈ I, (∑ d ∈ D, K d*F (i+d))^2) ≤ _
  calc
    _ ≤ ∑ i ∈ I, C*(∑ d ∈ D, K d*(F (i+d))^2) := sum_le_sum fun i _ => hRow i
    _ = C*(∑ d ∈ D, K d*(∑ i ∈ I, (F (i+d))^2)) := by
      rw [← mul_sum,sum_comm]
      simp_rw [mul_sum]
    _ ≤ C*(∑ d ∈ D, K d*B) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (hCol d) (hK d)) hC
    _ = C^2*B := by rw [← sum_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hC' _) hB

theorem amplitudeLevel_add_shift (i d : ℕ) :
    amplitudeLevel i = (1/2 : ℝ)^d*amplitudeLevel (i+d) := by
  rw [amplitudeLevel, amplitudeLevel, pow_add]
  have hB : (2:ℝ)^d ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [one_div,inv_pow]
  field_simp

/-- The source uses a shift of ceiling(j/2), so squaring the tail bound
gives the full exponential factor at order j. -/
theorem dyadic_tail_order_decay (j : ℕ) :
    (2*(1/2:ℝ)^((j+1)/2))^2 ≤ 4*(1/2:ℝ)^j := by
  rw [mul_pow,← pow_mul]
  have h : j ≤ ((j+1)/2)*2 := by omega
  have h' : (1/2:ℝ)^(((j+1)/2)*2) ≤ (1/2:ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  simpa only [show (2:ℝ)^2=4 by norm_num] using
    mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 4)

end YauGap.Endpoint
