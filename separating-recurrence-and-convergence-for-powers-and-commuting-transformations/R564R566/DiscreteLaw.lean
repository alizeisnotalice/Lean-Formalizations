module
public import Mathlib
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset

namespace PTZ.R564R566

abbrev IntWeights := AddMonoidAlgebra ℝ ℤ

def lawL1 (w : IntWeights) : ℝ := w.coeff.sum fun _ v => |v|

def lawMass (w : IntWeights) : ℝ := w.coeff.sum fun _ v=>v

def IsFiniteProb (w : IntWeights) : Prop := (∀ z,0≤w.coeff z) ∧ lawMass w=1

theorem lawL1_eq_sum (w : IntWeights) (S : Finset ℤ) (hS : w.coeff.support⊆S) :
    lawL1 w = ∑ z∈S,|w.coeff z| := by
  unfold lawL1 Finsupp.sum
  exact sum_subset hS (fun z hz hn=>by simp [Finsupp.notMem_support_iff.mp hn])

theorem lawL1_nonneg (w : IntWeights) : 0≤lawL1 w := by unfold lawL1 Finsupp.sum; positivity

theorem lawL1_single (z : ℤ) (c : ℝ) : lawL1 (AddMonoidAlgebra.single z c)=|c| := by
  simp only [lawL1,AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index,abs_zero]

theorem lawL1_add (a b : IntWeights) : lawL1 (a+b)≤lawL1 a+lawL1 b := by
  let S := a.coeff.support∪b.coeff.support
  have hS : (a+b).coeff.support⊆S := by simpa [S] using Finsupp.support_add (g₁:=a.coeff) (g₂:=b.coeff)
  rw [lawL1_eq_sum _ S hS,lawL1_eq_sum _ S subset_union_left,lawL1_eq_sum _ S subset_union_right,
    ←sum_add_distrib]
  exact sum_le_sum fun z _=>by simpa using abs_add_le (a.coeff z) (b.coeff z)

theorem lawL1_zero : lawL1 (0:IntWeights)=0 := by simp [lawL1]

theorem lawL1_sum {α : Type*} (S : Finset α) (f : α→IntWeights) :
    lawL1 (∑ i∈S,f i)≤∑ i∈S,lawL1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [lawL1_zero]
  | @insert i S hi ih => rw [sum_insert hi,sum_insert hi]; exact (lawL1_add _ _).trans (add_le_add le_rfl ih)

theorem lawL1_mul (a b : IntWeights) : lawL1 (a*b)≤lawL1 a*lawL1 b := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  calc
    _ ≤ ∑ i∈a.coeff.support, lawL1 (∑ j∈b.coeff.support,AddMonoidAlgebra.single (i+j) (a.coeff i*b.coeff j)) := lawL1_sum _ _
    _ ≤ ∑ i∈a.coeff.support, ∑ j∈b.coeff.support,lawL1 (AddMonoidAlgebra.single (i+j) (a.coeff i*b.coeff j)) :=
      sum_le_sum fun i _=>lawL1_sum _ _
    _ = _ := by simp_rw [lawL1_single,abs_mul,←mul_sum,←sum_mul,lawL1,Finsupp.sum]

theorem lawL1_neg (a : IntWeights) : lawL1 (-a)=lawL1 a := by
  unfold lawL1 Finsupp.sum
  simp

theorem lawL1_map (f : ℤ→ℤ) (a : IntWeights) :
    lawL1 (AddMonoidAlgebra.mapDomain f a)≤lawL1 a := by
  conv_lhs => rw [←AddMonoidAlgebra.sum_coeff_single a,AddMonoidAlgebra.mapDomain_sum]
  simp_rw [AddMonoidAlgebra.mapDomain_single]
  unfold Finsupp.sum
  refine (lawL1_sum _ _).trans_eq ?_
  simp_rw [lawL1_single,lawL1,Finsupp.sum]

theorem lawMass_eq_sum (w : IntWeights) (S : Finset ℤ) (hS : w.coeff.support⊆S) :
    lawMass w = ∑ z∈S,w.coeff z := by
  unfold lawMass Finsupp.sum
  exact sum_subset hS (fun z hz hn=>Finsupp.notMem_support_iff.mp hn)

theorem lawMass_add (a b : IntWeights) : lawMass (a+b)=lawMass a+lawMass b := by
  let S := a.coeff.support∪b.coeff.support
  have hS : (a+b).coeff.support⊆S := by simpa [S] using Finsupp.support_add (g₁:=a.coeff) (g₂:=b.coeff)
  rw [lawMass_eq_sum _ S hS,lawMass_eq_sum _ S subset_union_left,
    lawMass_eq_sum _ S subset_union_right,←sum_add_distrib]
  simp

def lawMassHom : IntWeights →+ ℝ where
  toFun := lawMass
  map_zero' := by simp [lawMass]
  map_add' := lawMass_add

theorem lawMass_single (z:ℤ) (c:ℝ) : lawMass (AddMonoidAlgebra.single z c)=c := by
  simp only [lawMass,AddMonoidAlgebra.coeff_single,Finsupp.sum_single_index]

theorem lawMass_mul (a b : IntWeights) : lawMass (a*b)=lawMass a*lawMass b := by
  rw [AddMonoidAlgebra.mul_def]
  unfold Finsupp.sum
  change lawMassHom (∑ i∈a.coeff.support,∑ j∈b.coeff.support,AddMonoidAlgebra.single (i+j) (a.coeff i*b.coeff j))=_
  simp_rw [map_sum,show ∀ z c,lawMassHom (AddMonoidAlgebra.single z c)=c from lawMass_single]
  rw [lawMass,lawMass]
  simp_rw [Finsupp.sum,←mul_sum,←sum_mul]

theorem lawL1_eq_mass {w : IntWeights} (hw : ∀ z,0≤w.coeff z) : lawL1 w=lawMass w := by
  unfold lawL1 lawMass Finsupp.sum
  simp_rw [abs_of_nonneg (hw _)]

theorem lawProb_mul {a b : IntWeights} (ha : IsFiniteProb a) (hb : IsFiniteProb b) :
    IsFiniteProb (a*b) := by
  refine ⟨?_,by rw [lawMass_mul,ha.2,hb.2,mul_one]⟩
  intro z; rw [AddMonoidAlgebra.coeff_mul]; unfold Finsupp.sum
  apply sum_nonneg; intro i hi
  apply sum_nonneg; intro j hj
  change 0 ≤ if i+j=z then a.coeff i*b.coeff j else 0
  split_ifs
  · exact mul_nonneg (ha.1 _) (hb.1 _)
  · exact le_rfl

theorem lawProb_map (f : ℤ→ℤ) {a : IntWeights} (ha : IsFiniteProb a) :
    IsFiniteProb (AddMonoidAlgebra.mapDomain f a) := by
  constructor
  · intro z
    rw [←AddMonoidAlgebra.sum_coeff_single a,AddMonoidAlgebra.mapDomain_sum]
    simp_rw [AddMonoidAlgebra.mapDomain_single]
    unfold Finsupp.sum
    rw [AddMonoidAlgebra.coeff_sum,Finset.sum_apply']
    apply sum_nonneg
    intro i hi
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    split_ifs <;> simp [ha.1]
  · rw [←AddMonoidAlgebra.sum_coeff_single a,AddMonoidAlgebra.mapDomain_sum]
    simp_rw [AddMonoidAlgebra.mapDomain_single]
    unfold Finsupp.sum
    change lawMassHom (∑ i∈a.coeff.support,AddMonoidAlgebra.single (f i) (a.coeff i))=1
    rw [map_sum]
    simp_rw [show ∀ z c,lawMassHom (AddMonoidAlgebra.single z c)=c from lawMass_single]
    exact ha.2

def lawTranslate (z : ℤ) (w : IntWeights) : IntWeights := AddMonoidAlgebra.single z 1*w

theorem lawTranslate_coeff (z j : ℤ) (w : IntWeights) :
    (lawTranslate z w).coeff j=w.coeff (j-z) := by
  rw [lawTranslate,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1; abel

theorem lawTranslate_l1 (z : ℤ) (w : IntWeights) : lawL1 (lawTranslate z w)=lawL1 w := by
  have h : ∀ u (a:IntWeights),lawL1 (lawTranslate u a)≤lawL1 a := by
    intro u a; unfold lawTranslate
    have h := lawL1_mul (AddMonoidAlgebra.single u 1) a
    rw [lawL1_single,abs_one,one_mul] at h
    exact h
  apply le_antisymm (h z w)
  have he : lawTranslate (-z) (lawTranslate z w)=w := by
    unfold lawTranslate; rw [←mul_assoc,AddMonoidAlgebra.single_mul_single,neg_add_cancel,mul_one]
    simp
  simpa [he] using h (-z) (lawTranslate z w)

end PTZ.R564R566
