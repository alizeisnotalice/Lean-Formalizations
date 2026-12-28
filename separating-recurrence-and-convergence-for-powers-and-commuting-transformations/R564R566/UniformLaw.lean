module
public import R564R566.DiscreteLaw
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def intDirac (z : ℤ) : IntWeights := AddMonoidAlgebra.single z 1

theorem intDirac_zero : intDirac 0=1 := rfl

theorem intDirac_mul (z w : ℤ) : intDirac z*intDirac w=intDirac (z+w) := by
  simp only [intDirac,AddMonoidAlgebra.single_mul_single,one_mul]

theorem lawProb_dirac (z : ℤ) : IsFiniteProb (intDirac z) := by
  refine ⟨?_,lawMass_single _ _⟩
  intro j; simp only [intDirac,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  split_ifs <;> norm_num

theorem lawL1_sub (a b : IntWeights) : lawL1 (a-b)≤lawL1 a+lawL1 b := by
  rw [sub_eq_add_neg]
  exact (lawL1_add _ _).trans_eq (by rw [lawL1_neg])

theorem lawTranslate_add (a b : ℤ) (w : IntWeights) :
    lawTranslate (a+b) w=lawTranslate a (lawTranslate b w) := by
  change intDirac (a+b)*w=intDirac a*(intDirac b*w)
  rw [←intDirac_mul,mul_assoc]

theorem lawTranslate_zero (w : IntWeights) : lawTranslate 0 w=w := by
  change intDirac 0*w=w; rw [intDirac_zero,one_mul]

theorem lawTranslate_sub (z : ℤ) (w v : IntWeights) :
    lawTranslate z (w-v)=lawTranslate z w-lawTranslate z v := by simp [lawTranslate,mul_sub]

theorem lawTranslate_single (z w : ℤ) (c : ℝ) :
    lawTranslate z (AddMonoidAlgebra.single w c)=AddMonoidAlgebra.single (z+w) c := by
  simp only [lawTranslate,AddMonoidAlgebra.single_mul_single,one_mul]

def uniformIntLaw (H : ℕ) : IntWeights :=
  ∑ j∈range H,AddMonoidAlgebra.single ((j:ℤ)+1) ((H:ℝ)⁻¹)

theorem uniformIntLaw_coeff (H : ℕ) (z : ℤ) :
    (uniformIntLaw H).coeff z=if 1≤z ∧ z≤(H:ℤ) then (H:ℝ)⁻¹ else 0 := by
  classical
  rw [uniformIntLaw,AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases h : 1≤z ∧ z≤(H:ℤ)
  · rw [if_pos h,Finset.sum_eq_single (z-1).toNat]
    · have he : (((z-1).toNat:ℕ):ℤ)+1=z := by omega
      rw [he,if_pos rfl]
    · intro i hi hne
      have hx : (i:ℤ)+1≠z := by omega
      rw [if_neg (Ne.symm hx)]
    · intro hn; exfalso; apply hn; rw [mem_range]; omega
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    have hx : (i:ℤ)+1≠z := by omega
    rw [if_neg (Ne.symm hx)]

theorem uniformIntLaw_prob {H : ℕ} (hH : 0<H) : IsFiniteProb (uniformIntLaw H) := by
  constructor
  · intro z; rw [uniformIntLaw_coeff]; split_ifs <;> positivity
  · change lawMassHom (∑ j∈range H,AddMonoidAlgebra.single ((j:ℤ)+1) ((H:ℝ)⁻¹))=1
    rw [map_sum]
    simp_rw [show ∀ z c,lawMassHom (AddMonoidAlgebra.single z c)=c from lawMass_single]
    rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ (by exact_mod_cast hH.ne')]

theorem uniformIntLaw_step (H : ℕ) :
    lawTranslate 1 (uniformIntLaw H)-uniformIntLaw H =
      AddMonoidAlgebra.single ((H:ℤ)+1) ((H:ℝ)⁻¹) - AddMonoidAlgebra.single 1 ((H:ℝ)⁻¹) := by
  classical
  ext z
  change (lawTranslate 1 (uniformIntLaw H)).coeff z-(uniformIntLaw H).coeff z=_
  rw [lawTranslate_coeff,uniformIntLaw_coeff,uniformIntLaw_coeff]
  change _ = (AddMonoidAlgebra.single _ _ : IntWeights).coeff z - (AddMonoidAlgebra.single _ _ : IntWeights).coeff z
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases hH : H=0
  · simp [hH]
  · split_ifs <;> try (exfalso; omega)
    all_goals ring

theorem uniformIntLaw_step_bound (H : ℕ) :
    lawL1 (lawTranslate 1 (uniformIntLaw H)-uniformIntLaw H)≤2/(H:ℝ) := by
  rw [uniformIntLaw_step]
  refine (lawL1_sub _ _).trans_eq ?_
  rw [lawL1_single,lawL1_single,abs_of_nonneg (show 0≤(H:ℝ)⁻¹ by positivity),div_eq_mul_inv,two_mul]

theorem translate_nat_bound (w : IntWeights) (h : ℕ) :
    lawL1 (lawTranslate (h:ℤ) w-w)≤(h:ℝ)*lawL1 (lawTranslate 1 w-w) := by
  induction h with
  | zero => simp [lawTranslate_zero,lawL1_zero]
  | succ h ih =>
    have he : lawTranslate (↑(h+1):ℤ) w-w =
        lawTranslate (h:ℤ) (lawTranslate 1 w-w)+(lawTranslate (h:ℤ) w-w) := by
      rw [lawTranslate_sub,←lawTranslate_add,Nat.cast_add,Nat.cast_one]; abel
    rw [he]
    refine (lawL1_add _ _).trans ?_
    rw [lawTranslate_l1,Nat.cast_succ,add_mul,one_mul]
    linarith

theorem translate_neg_bound (w : IntWeights) (h : ℤ) :
    lawL1 (lawTranslate (-h) w-w)=lawL1 (lawTranslate h w-w) := by
  rw [←lawTranslate_l1 h (lawTranslate (-h) w-w),lawTranslate_sub,←lawTranslate_add,
    add_neg_cancel,lawTranslate_zero]
  rw [show w-lawTranslate h w=-(lawTranslate h w-w) by abel,lawL1_neg]

theorem uniformIntLaw_translate (H : ℕ) (h : ℤ) :
    lawL1 (lawTranslate h (uniformIntLaw H)-uniformIntLaw H)≤2*|(h:ℝ)|/(H:ℝ) := by
  have hn := translate_nat_bound (uniformIntLaw H) h.natAbs
  have he : lawL1 (lawTranslate h (uniformIntLaw H)-uniformIntLaw H) =
      lawL1 (lawTranslate (h.natAbs:ℤ) (uniformIntLaw H)-uniformIntLaw H) := by
    cases h with
    | ofNat n => rfl
    | negSucc n => exact translate_neg_bound _ (↑(n+1):ℤ)
  rw [he]
  refine hn.trans ((mul_le_mul_of_nonneg_left (uniformIntLaw_step_bound H) (Nat.cast_nonneg _)).trans_eq ?_)
  have hh : (h.natAbs:ℝ)=|(h:ℝ)| := by
    cases h with
    | ofNat n => simp [abs_of_nonneg]
    | negSucc n => simp only [Int.natAbs_negSucc,Int.cast_negSucc,Nat.cast_succ]; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) n])]; ring
  rw [hh]; ring

end PTZ.R564R566
