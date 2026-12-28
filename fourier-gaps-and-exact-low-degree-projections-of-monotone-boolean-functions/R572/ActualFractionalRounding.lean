module
public import R572.ActualFractionalPerturb
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def thresholdRound {n:ℕ} (F:Cube n→ℝ) (x:Cube n) : Bool := if F x=1 then true else false

theorem thresholdRound_exact {n:ℕ} (F:Cube n→ℝ) {x:Cube n} (h:F x=0∨F x=1) :
    boolReal (thresholdRound F) x=F x := by
  rcases h with h|h <;> simp [boolReal,thresholdRound,boolVal,h]

theorem fractional_outside_boolean {n:ℕ} (A:Finset (Cube n)) (F:Cube n→ℝ)
    (hRange:∀x,F x∈Icc (0:ℝ) 1) (hOut:∀x∉A,F x=0∨F x=1)
    {x:Cube n} (hx:x∉fractionalSet A F) : F x=0∨F x=1 := by
  by_cases h:x∈A
  · have hh:=hRange x
    by_contra! hne
    exact hx (Finset.mem_filter.mpr ⟨h,lt_of_le_of_ne hh.1 (Ne.symm hne.1),lt_of_le_of_ne hh.2 hne.2⟩)
  · exact hOut x h

theorem monomial_range {n:ℕ} (S:Finset (Fin n)) (x:Cube n) : monomial S x∈Icc (0:ℝ) 1 := by
  rw [monomial_bool];split_ifs <;> norm_num

theorem fractional_round_moment_error {n:ℕ} (A:Finset (Cube n)) (F:Cube n→ℝ)
    (hRange:∀x,F x∈Icc (0:ℝ) 1) (hOut:∀x∉A,F x=0∨F x=1)
    (S:Finset (Fin n)) : |moment (boolReal (thresholdRound F)) S-moment F S|≤(fractionalSet A F).card := by
  let J:=fractionalSet A F
  unfold moment
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x:Cube n,|(boolReal (thresholdRound F) x*monomial S x-F x*monomial S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x:Cube n,if x∈J then (1:ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx:x∈J
      · rw [if_pos hx,←sub_mul,abs_mul]
        have hm:=monomial_range S x
        have hF:=hRange x
        have hB:boolReal (thresholdRound F) x∈Icc (0:ℝ) 1 := by
          unfold boolReal;cases thresholdRound F x <;> norm_num [boolVal]
        have hAbs:|boolReal (thresholdRound F) x-F x|≤1 := abs_le.mpr ⟨by linarith [hB.1,hF.2],by linarith [hB.2,hF.1]⟩
        rw [abs_of_nonneg hm.1]
        exact (mul_le_mul hAbs hm.2 hm.1 (by norm_num)).trans_eq (by norm_num)
      · rw [if_neg hx,thresholdRound_exact F (fractional_outside_boolean A F hRange hOut hx),sub_self,abs_zero]
    _=_ := by rw [Finset.sum_ite];simp [J]

theorem fractional_round_small_error {n d:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ)
    (hRange:∀x,H x∈Icc (0:ℝ) 1) (hOut:∀x∉A,H x=0∨H x=1) :
    ∃ f:BoolFunction n,(∀x∉A,boolReal f x=H x) ∧
      ∀ S:Finset (Fin n),S.card≤d→|moment (boolReal f) S-moment H S|≤(lowIndex n d).card := by
  obtain ⟨F,hF,hFout,hMom,hCard⟩:=fractional_reduce (d:=d) A H hRange
  have hBool:∀x∉A,F x=0∨F x=1:=by intro x hx;rw [hFout x hx];exact hOut x hx
  refine ⟨thresholdRound F,?_,?_⟩
  · intro x hx
    rw [thresholdRound_exact F (hBool x hx),hFout x hx]
  · intro S hS
    rw [←hMom S hS]
    exact (fractional_round_moment_error A F hF hBool S).trans (by exact_mod_cast hCard)

theorem fractional_round_reserve_error {n d:ℕ} (A P:Finset (Cube n)) (p:Cube n→Bool) (H:Cube n→ℝ)
    (hRange:∀x,H x∈Icc (0:ℝ) 1) (hPreset:∀x∈P,H x=boolVal (p x))
    (hOut:∀x∉A∪P,H x=0∨H x=1) (hInt:integerMoments d H) :
    ∃ f:BoolFunction n,(∀x∉A,boolReal f x=H x) ∧
      ∀ S:Finset (Fin n),S.card≤d→∃z:ℤ,moment H S-moment (boolReal f) S=z ∧ z.natAbs≤(lowIndex n d).card := by
  have hBoolean:∀x∉A,H x=0∨H x=1 := by
    intro x hx
    by_cases hp:x∈P
    · rw [hPreset x hp];cases p x <;> simp [boolVal]
    · exact hOut x (fun h=>(Finset.mem_union.mp h).elim hx hp)
  obtain ⟨f,hFix,hErr⟩:=fractional_round_small_error (d:=d) A H hRange hBoolean
  refine ⟨f,hFix,?_⟩
  intro S hS
  obtain ⟨z,hz⟩:=hInt S hS
  obtain ⟨q,hq⟩:=boolean_integer_moments (d:=d) f S hS
  refine ⟨z-q,by rw [hz,hq,Int.cast_sub],?_⟩
  have h:=hErr S hS
  rw [hz,hq,←Int.cast_sub,←Int.cast_abs,←Nat.cast_natAbs] at h
  rw [show (q-z).natAbs=(z-q).natAbs by rw [←Int.natAbs_neg];congr 1;omega] at h
  exact_mod_cast h

end R572
