module
public import R572.ActualReserveOperation
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem ReserveSystem.operationMoment_isInt {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d) (T:Finset (Fin n)) :
    ∃z:ℤ,D.operationMoment op T=(z:ℝ) := by
  obtain ⟨a,ha⟩:=boolean_integer_moments (d:=T.card) (D.flipSelected D.preset {op}) T le_rfl
  obtain ⟨b,hb⟩:=boolean_integer_moments (d:=T.card) D.preset T le_rfl
  have h:=D.flipSelected_moment D.preset (fun _ _=>rfl) {op} T
  simp only [Finset.sum_singleton] at h
  refine ⟨a-b,?_⟩
  rw [ha,hb] at h
  rw [Int.cast_sub]
  linarith

def ReserveSystem.operationInt {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d) (T:Finset (Fin n)):ℤ :=
  Classical.choose (D.operationMoment_isInt op T)

theorem ReserveSystem.operationInt_cast {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d) (T:Finset (Fin n)) :
    (D.operationInt op T:ℝ)=D.operationMoment op T := (Classical.choose_spec (D.operationMoment_isInt op T)).symm

def intSign (b:Bool):ℤ:=if b then 1 else -1

theorem intSign_cast (b:Bool) : (intSign b:ℝ)=switchSign b := by cases b <;> norm_num [intSign,switchSign]

theorem ReserveSystem.operationInt_low {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d)
    (T:Finset (Fin n)) (hT:T.card≤reserveDegree op) :
    D.operationInt op T=if T=reserveMonomial op then intSign (reservePolarity op) else 0 := by
  apply Int.cast_injective (α:=ℝ)
  rw [D.operationInt_cast,D.operationMoment_low op T hT]
  by_cases h:T=reserveMonomial op <;> simp [h,intSign_cast]

theorem ReserveSystem.operationInt_bound {n d:ℕ} (D:ReserveSystem n d) (op:ReserveOperation n d)
    (T:Finset (Fin n)) : (D.operationInt op T).natAbs≤4^d := by
  have h:=D.operationMoment_bound op T
  rw [←D.operationInt_cast,←Int.cast_abs,←Nat.cast_natAbs] at h
  exact_mod_cast h

theorem intSign_natAbs (z:ℤ) : (z.natAbs:ℤ)*intSign (decide (0≤z))=z := by
  by_cases h:0≤z
  · simp [intSign,h,Int.natAbs_of_nonneg h]
  · have he:z<0:=lt_of_not_ge h
    simp [intSign,h]
    rw [abs_of_neg he,neg_neg]

def operationCopies {n d:ℕ} (S:↥(lowIndex n d)) (z:ℤ):Finset (ReserveOperation n d) :=
  (Finset.univ.filter (fun i:Fin (reserveCopies n d)=>i.val<z.natAbs)).image
    (fun i=>(S,decide (0≤z),i))

theorem operationCopies_mem {n d:ℕ} (S:↥(lowIndex n d)) (z:ℤ) (op:ReserveOperation n d) :
    op∈operationCopies S z ↔ op.1=S∧reservePolarity op=decide (0≤z)∧op.2.2.val<z.natAbs := by
  unfold operationCopies
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact ⟨rfl,rfl,(Finset.mem_filter.mp hi).2⟩
  · rintro ⟨h1,h2,h3⟩
    refine Finset.mem_image.mpr ⟨op.2.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h3⟩,?_⟩
    exact Prod.ext h1.symm (Prod.ext h2.symm rfl)

theorem operationCopies_card {n d:ℕ} (S:↥(lowIndex n d)) (z:ℤ) (hz:z.natAbs≤reserveCopies n d) :
    (operationCopies S z).card=z.natAbs := by
  unfold operationCopies
  rw [Finset.card_image_of_injective]
  · have he:(Finset.univ.filter (fun i:Fin (reserveCopies n d)=>i.val<z.natAbs))=
        (Finset.univ:Finset (Fin z.natAbs)).map (Fin.castLEEmb hz) := by
      ext i
      constructor
      · intro h
        refine Finset.mem_map.mpr ⟨⟨i.val,(Finset.mem_filter.mp h).2⟩,Finset.mem_univ _,?_⟩
        rfl
      · intro h
        obtain ⟨j,_,rfl⟩:=Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
    rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · intro i j h
    exact congrArg (fun op:ReserveOperation n d=>op.2.2) h

theorem operationCopies_sum_low {n d:ℕ} (D:ReserveSystem n d) (S:↥(lowIndex n d)) (z:ℤ)
    (hz:z.natAbs≤reserveCopies n d) {T:Finset (Fin n)} (hT:T.card≤S.val.card) :
    ∑ op∈operationCopies S z,D.operationInt op T=if T=S.val then z else 0 := by
  calc
    _ = ∑ op∈operationCopies S z,if T=S.val then intSign (decide (0≤z)) else 0 := by
      apply Finset.sum_congr rfl
      intro op hop
      obtain ⟨he,hpol,hc⟩:=(operationCopies_mem S z op).mp hop
      have hDegree:reserveDegree op=S.val.card:=by unfold reserveDegree reserveMonomial;rw [he]
      rw [D.operationInt_low op T (hDegree.symm ▸ hT)]
      have hMon:reserveMonomial op=S.val:=congrArg Subtype.val he
      rw [hMon,hpol]
    _ = _ := by
      by_cases h:T=S.val
      · simp only [if_pos h,Finset.sum_const,operationCopies_card S z hz,nsmul_eq_mul]
        exact intSign_natAbs z
      · simp [h]

end R572
