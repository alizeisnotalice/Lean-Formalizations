module
public import R533.ActualWrappedAngles
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Sigma

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem angle_sum_cos_oddTurn_fintype {ι:Type*}[Fintype ι]
    (hl:4≤Fintype.card ι)(x:ι→ℝ)(h:oddTurn (∑i,x i)):
    (∑i,cos (x i))≤(Fintype.card ι:ℝ)*cos (π/Fintype.card ι) ∧
    ((∑i,cos (x i))=(Fintype.card ι:ℝ)*cos (π/Fintype.card ι)→
      (∀i,wrappedAngle (x i)=π/Fintype.card ι)∨
      (∀i,wrappedAngle (x i)= -(π/Fintype.card ι))) :=by
  classical
  let e:=Fintype.equivFin ι
  let y:Fin (Fintype.card ι)→ℝ:=fun j=>x (e.symm j)
  have hsum:(∑j,y j)=∑i,x i:=Fintype.sum_equiv e.symm _ _ fun _=>rfl
  have hcos:(∑j,cos (y j))=∑i,cos (x i):=Fintype.sum_equiv e.symm _ _ fun _=>rfl
  have H:=angle_sum_cos_oddTurn hl y (hsum.symm ▸ h)
  rw[hcos] at H
  refine ⟨H.1,fun he=>?_⟩
  rcases H.2 he with H|H
  · left
    intro i
    simpa[y] using H (e i)
  · right
    intro i
    simpa[y] using H (e i)

def angleSign (k:ℤ):ℝ:=if k=0 then 0 else if 0<k then 1 else -1

theorem angleSign_cases (k:ℤ)(hk:k≠0):angleSign k=1∨angleSign k=-1 :=by
  by_cases h:0<k
  · exact Or.inl (by simp[angleSign,hk,h])
  · exact Or.inr (by simp[angleSign,hk,h])

theorem angleSign_abs_le (k:ℤ):|angleSign k|≤1 :=by
  by_cases h:k=0
  · simp[angleSign,h]
  rcases angleSign_cases k h with h|h <;> simp[h]

theorem natAbs_real (k:ℤ):(k.natAbs:ℝ)=|(k:ℝ)| :=by
  have h:=congrArg (fun z:ℤ=>(z:ℝ)) (Int.natCast_natAbs k)
  simpa only [Int.cast_natCast,Int.cast_abs] using h

theorem angleSign_mul (k:ℤ): (k:ℝ)*angleSign k=(k.natAbs:ℝ):=by
  rw[natAbs_real]
  by_cases h:k=0
  · simp[h]
  by_cases hpos:0<k
  · have hR:0≤(k:ℝ):=by exact_mod_cast hpos.le
    simp[angleSign,h,hpos,abs_of_nonneg hR]
  · have hR:(k:ℝ)≤0:=by exact_mod_cast le_of_not_gt hpos
    simp[angleSign,h,hpos,abs_of_nonpos hR]

theorem natAbs_mul_angleSign (k:ℤ):(k.natAbs:ℝ)*angleSign k=(k:ℝ):=by
  rw[natAbs_real]
  by_cases h:k=0
  · simp[h]
  by_cases hpos:0<k
  · have hR:0≤(k:ℝ):=by exact_mod_cast hpos.le
    simp[angleSign,h,hpos,abs_of_nonneg hR]
  · have hR:(k:ℝ)≤0:=by exact_mod_cast le_of_not_gt hpos
    simp[angleSign,h,hpos,abs_of_nonpos hR]

theorem angleSign_cos (k:ℤ)(x:ℝ)(hk:k≠0):cos (angleSign k*x)=cos x:=by
  rcases angleSign_cases k hk with h|h <;> simp[h,Real.cos_neg]

def relationLength {m:ℕ}(k:Fin m→ℤ):ℕ:=∑i,(k i).natAbs

def relationDot {m:ℕ}(k:Fin m→ℤ)(x:Fin m→ℝ):ℝ:=∑i,(k i:ℝ)*x i

def relationWeight {m:ℕ}(k:Fin m→ℤ)(i:Fin m):ℝ:=((k i).natAbs:ℝ)/relationLength k

def cosineWeight {m:ℕ}(w x:Fin m→ℝ):ℝ:=∑i,w i*cos (x i)

def phaseCongruent (x t:ℝ):Prop:=∃r:ℤ,x=t+(r:ℝ)*(2*π)

theorem relation_repeated_upper {m:ℕ}(k:Fin m→ℤ)(hl:4≤relationLength k)
    (x:Fin m→ℝ)(h:phaseCongruent (relationDot k x) π):
    cosineWeight (relationWeight k) x≤cos (π/relationLength k) ∧
    (cosineWeight (relationWeight k) x=cos (π/relationLength k)→
      (∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*(π/relationLength k)))∨
      (∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k))))) :=by
  classical
  let I:=Σ i:Fin m,Fin (k i).natAbs
  let y:I→ℝ:=fun p=>angleSign (k p.1)*x p.1
  have hcard:Fintype.card I=relationLength k:=by simp[I,relationLength,Fintype.card_sigma]
  have hsum:(∑p,y p)=relationDot k x:=by
    rw[Fintype.sum_sigma]
    unfold relationDot
    apply Finset.sum_congr rfl
    intro i _
    simp only[y,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [←mul_assoc,natAbs_mul_angleSign]
  have hc:(∑p,cos (y p))=∑i,((k i).natAbs:ℝ)*cos (x i):=by
    rw[Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only[y,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases hz:k i=0
    · simp[hz]
    · rw[angleSign_cos _ _ hz]
  have hodd:oddTurn (∑p,y p):=by rw[hsum]; exact h
  have H:=angle_sum_cos_oddTurn_fintype (by rw[hcard]; exact hl) y hodd
  rw[hcard,hc] at H
  have hlR:0<(relationLength k:ℝ):=by exact_mod_cast (show 0<relationLength k by omega)
  have hW:cosineWeight (relationWeight k) x=(∑i,((k i).natAbs:ℝ)*cos (x i))/(relationLength k:ℝ):=by
    unfold cosineWeight relationWeight
    rw[Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  refine ⟨?_,fun he=>?_⟩
  · rw[hW]
    exact (div_le_iff₀ hlR).2 (by simpa only[mul_comm] using H.1)
  have heq:(∑i,((k i).natAbs:ℝ)*cos (x i))=(relationLength k:ℝ)*cos (π/relationLength k):=by
    rw[hW] at he
    have hh:=(div_eq_iff hlR.ne').1 he
    linarith
  have hsign (i:Fin m)(hi:k i≠0):angleSign (k i)=1∨angleSign (k i)=-1:=angleSign_cases _ hi
  have hp (i:Fin m)(hi:k i≠0):0<(k i).natAbs:=by omega
  have hLift (i:Fin m)(hi:k i≠0)(r:ℝ)
      (hr:wrappedAngle (angleSign (k i)*x i)=r):
      phaseCongruent (x i) (angleSign (k i)*r):=by
    let q:=toIocDiv Real.two_pi_pos (-π) (angleSign (k i)*x i)
    have hQ:angleSign (k i)*x i-(q:ℝ)*(2*π)=r:=by
      rw[wrappedAngle_eq] at hr
      exact hr
    rcases hsign i hi with ht|ht
    · refine ⟨q,?_⟩
      rw[ht] at hQ ⊢
      linarith
    · refine ⟨-q,?_⟩
      rw[ht] at hQ ⊢
      push_cast
      linarith
  rcases H.2 heq with hpos|hneg
  · left
    intro i hi
    exact hLift i hi _ (hpos ⟨i,⟨0,hp i hi⟩⟩)
  · right
    intro i hi
    have h' := hLift i hi _ (hneg ⟨i,⟨0,hp i hi⟩⟩)
    simpa only[mul_neg] using h'
end
end R533.Actual
