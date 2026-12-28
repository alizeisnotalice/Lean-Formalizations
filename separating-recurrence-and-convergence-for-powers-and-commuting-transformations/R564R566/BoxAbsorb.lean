module
public import R564R566.BoxSupport
@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Finset Filter
namespace PTZ.R564R566

structure ParameterBoxes where
  count : ℕ→ℕ
  coeff : ℕ→ℕ→ℤ
  orderCoeff : ℕ→ℤ
  orderMax : ℕ→ℕ
  H : ℝ→ℕ→ℕ
  J : ℝ→ℕ→ℕ
  H_pos : ∀ u i,0<H u i
  J_pos : ∀ u i,0<J u i
  orderMax_pos : ∀ i,0<orderMax i

def boxCoords (B : ParameterBoxes) (m N : ℕ) : Finset (ℕ×ℕ) :=
  (Icc m N).biUnion fun i=>(range (B.count i+1)).image (Prod.mk i)

theorem mem_boxCoords (B : ParameterBoxes) (m N : ℕ) (q : ℕ×ℕ) :
    q∈boxCoords B m N ↔ m≤q.1 ∧ q.1≤N ∧ q.2≤B.count q.1 := by
  constructor
  · intro h
    obtain ⟨i,hi,hq⟩:=mem_biUnion.mp h
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hq
    rw [mem_Icc] at hi; rw [mem_range] at hj
    exact ⟨hi.1,hi.2,by change j≤B.count i; omega⟩
  · rintro ⟨hm,hN,hq⟩
    exact mem_biUnion.mpr ⟨q.1,mem_Icc.mpr ⟨hm,hN⟩,mem_image.mpr ⟨q.2,mem_range.mpr (by omega),by cases q; rfl⟩⟩

def boxCoeff (B : ParameterBoxes) (q : ℕ×ℕ) : ℤ :=
  if q.2=0 then B.orderCoeff q.1 else B.coeff q.1 (q.2-1)

def boxLength (B : ParameterBoxes) (u : ℝ) (q : ℕ×ℕ) : ℕ :=
  if q.2=0 then B.J u q.1 else B.H u q.1

def boxLowerLength (B : ParameterBoxes) (u : ℝ) (N : ℕ) (q : ℕ×ℕ) : ℕ :=
  if q.2=0 then (if q.1=N then B.orderMax q.1 else B.J u q.1) else B.H u q.1

def boxLowerLaw (B : ParameterBoxes) (u : ℝ) (N : ℕ) (t : ℤ) (q : ℕ×ℕ) : IntWeights :=
  if q=(N,0) then intDirac t else uniformIntLaw (boxLength B u q)

def boxSigma (B : ParameterBoxes) (u : ℝ) (r N : ℕ) (t : ℤ) : IntWeights :=
  ∏ q∈boxCoords B r N,scaledLaw (boxCoeff B q) (boxLowerLaw B u N t q)

def boxBudget (B : ParameterBoxes) (u v : ℝ) (i : ℕ) : ℝ :=
  (B.count i:ℝ)*(B.H u i:ℝ)/(B.H v i:ℝ)+((B.J u i:ℝ)+(B.orderMax i:ℝ))/(B.J v i:ℝ)

theorem boxLength_pos (B : ParameterBoxes) (u : ℝ) (q : ℕ×ℕ) : 0<boxLength B u q := by
  unfold boxLength; split <;> first | exact B.H_pos _ _ | exact B.J_pos _ _

theorem boxSigma_prob (B : ParameterBoxes) (u : ℝ) (r N : ℕ) (t : ℤ) : IsFiniteProb (boxSigma B u r N t) := by
  apply lawProb_prod
  intro q hq
  apply scaledLaw_prob
  unfold boxLowerLaw; split
  · exact lawProb_dirac _
  · exact uniformIntLaw_prob (boxLength_pos _ _ _)

theorem boxLowerLaw_bound (B : ParameterBoxes) (u : ℝ) (N : ℕ) (t : ℤ)
    (ht:1≤t ∧ t≤(B.orderMax N:ℤ)) (q : ℕ×ℕ) {b:ℤ}
    (hb:(boxLowerLaw B u N t q).coeff b≠0) : |(b:ℝ)|≤(boxLowerLength B u N q:ℝ) := by
  unfold boxLowerLaw at hb
  by_cases hq : q=(N,0)
  · rw [if_pos hq] at hb
    have he := dirac_support hb
    subst q; subst b
    simp only [boxLowerLength,if_pos rfl]
    rw [abs_of_nonneg (by exact_mod_cast (show 0≤t by omega))]
    exact_mod_cast ht.2
  · rw [if_neg hq] at hb
    obtain ⟨h1,h2⟩:=uniformIntLaw_support hb
    rw [abs_of_nonneg (by exact_mod_cast (show 0≤b by omega))]
    have he : boxLowerLength B u N q=boxLength B u q := by
      unfold boxLowerLength boxLength
      split <;> rename_i h
      · rw [if_neg (fun h1=>hq (Prod.ext h1 h))]
      · rfl
    rw [he]; exact_mod_cast h2

theorem boxCoords_sum {A:Type*} [AddCommMonoid A] (B : ParameterBoxes) (m N : ℕ) (f : ℕ×ℕ→A) :
    (∑ q∈boxCoords B m N,f q)=∑ i∈Icc m N,∑ j∈range (B.count i+1), f (i,j) := by
  classical
  rw [boxCoords,sum_biUnion]
  · apply sum_congr rfl; intro i hi
    exact sum_image (fun x hx y hy h=>congrArg Prod.snd h)
  · intro i hi j hj hn
    change Disjoint ((range (B.count i+1)).image (Prod.mk i)) ((range (B.count j+1)).image (Prod.mk j))
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨k,hk,hr⟩:=mem_image.mp hq
    obtain ⟨l,hl,hs⟩:=mem_image.mp hq'
    exact hn (by simpa using congrArg Prod.fst (hr.trans hs.symm))

theorem boxBudget_nonneg (B : ParameterBoxes) (u v : ℝ) (i : ℕ) : 0≤boxBudget B u v i := by
  unfold boxBudget; positivity

theorem box_lower_sum_bound (B : ParameterBoxes) (u v : ℝ) (m N : ℕ) :
    (∑q∈boxCoords B m N,2*(boxLowerLength B u N q:ℝ)/(boxLength B v q:ℝ)) ≤
      ∑i∈Icc m N,2*boxBudget B u v i := by
  rw [boxCoords_sum]
  apply sum_le_sum; intro i hi
  rw [sum_range_succ']
  simp only [boxLowerLength,boxLength,ite_true,Nat.succ_ne_zero,if_false,sum_const,card_range,nsmul_eq_mul]
  unfold boxBudget
  have hj : ((if i=N then B.orderMax i else B.J u i):ℝ)≤(B.J u i:ℝ)+(B.orderMax i:ℝ) := by
    split <;> push_cast <;> linarith [Nat.cast_nonneg (α:=ℝ) (B.J u i),Nat.cast_nonneg (α:=ℝ) (B.orderMax i)]
  have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (show (0:ℝ)≤2 by norm_num)) (Nat.cast_nonneg (B.J v i))
  push_cast
  linarith [show (B.count i:ℝ)*(2*(B.H u i:ℝ)/(B.H v i:ℝ)) =
    2*((B.count i:ℝ)*(B.H u i:ℝ)/(B.H v i:ℝ)) by ring,
    show 2*((B.J u i:ℝ)+(B.orderMax i:ℝ))/(B.J v i:ℝ) =
      2*(((B.J u i:ℝ)+(B.orderMax i:ℝ))/(B.J v i:ℝ)) by ring]

theorem box_absorption_bound (B : ParameterBoxes) (u v : ℝ) (r m N M : ℕ)
    (hr : r ≤ m) (hm : m ≤ N) (hNM : N < M) (t z h : ℤ)
    (ht:1≤t ∧ t≤(B.orderMax N:ℤ))
    (hh:(boxSigma B u m N t).coeff h≠0) :
    lawL1 (lawTranslate h (boxSigma B v r M z)-boxSigma B v r M z) ≤
      ∑i∈Icc m N,2*boxBudget B u v i := by
  classical
  let S:=boxCoords B m N
  let U:=boxCoords B r M
  let T:=U.erase (M,0)
  have hM : (M,0)∈U := (mem_boxCoords _ _ _ _).mpr ⟨by omega,le_rfl,Nat.zero_le _⟩
  have hst : S⊆T := by
    intro q hq
    obtain ⟨ha,hb,hc⟩:=(mem_boxCoords B m N q).mp hq
    apply mem_erase.mpr
    exact ⟨fun he=>by subst q; omega,(mem_boxCoords _ _ _ _).mpr ⟨by omega,by omega,hc⟩⟩
  have hS : boxSigma B v r M z =
      (∏q∈T,scaledLaw (boxCoeff B q) (uniformIntLaw (boxLength B v q))) *
        scaledLaw (boxCoeff B (M,0)) (intDirac z) := by
    change (∏q∈U,scaledLaw (boxCoeff B q) (boxLowerLaw B v M z q)) = _
    conv_lhs => rw [←insert_erase hM,prod_insert (notMem_erase (M,0) U),mul_comm]
    congr 1
    · apply prod_congr rfl; intro q hq
      simp only [boxLowerLaw,if_neg (mem_erase.mp hq).1]
    · simp only [boxLowerLaw,ite_true]
  rw [hS]
  exact (lawL1_shift_mul h _ _ (scaledLaw_prob _ (lawProb_dirac _))).trans
    ((arbitrary_box_absorption S T hst (boxCoeff B) (boxLength B v) (boxLowerLength B u N)
      (boxLowerLaw B u N t) (fun q hq=>boxLength_pos B v q) (fun q hq w hw=>boxLowerLaw_bound B u N t ht q hw)
      h hh).trans (box_lower_sum_bound B u v m N))

end PTZ.R564R566
