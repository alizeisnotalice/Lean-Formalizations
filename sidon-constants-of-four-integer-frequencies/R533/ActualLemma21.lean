module
public import R533.ActualRankOneOrbit

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

theorem relationLength_balance {m:ℕ}(k:Fin m→ℤ)(h:∑i,k i=0):
    (∑i,(k i).toNat)=(∑i,(-k i).toNat)∧relationLength k=2*(∑i,(k i).toNat):=by
  have hparts (i:Fin m):(k i)=((k i).toNat:ℤ)-((-k i).toNat:ℤ):=by omega
  have habs(i:Fin m):(k i).natAbs=(k i).toNat+(-k i).toNat:=by omega
  have he:((∑i,(k i).toNat:ℕ):ℤ)-((∑i,(-k i).toNat:ℕ):ℤ)=0:=by
    push_cast
    rw[←Finset.sum_sub_distrib,←h]
    exact Finset.sum_congr rfl fun i _=>(hparts i).symm
  have hn:(∑i,(k i).toNat)=(∑i,(-k i).toNat):=by omega
  refine ⟨hn,?_⟩
  unfold relationLength
  simp_rw[habs,Finset.sum_add_distrib]
  omega

theorem nat_sum_one_single {m:ℕ}(u:Fin m→ℕ)(hu:∑i,u i=1):
    ∃j,∀i,u i=if i=j then 1 else 0:=by
  classical
  have hj:∃j,u j≠0:=by
    by_contra! h
    simp[h] at hu
  obtain ⟨j,hj⟩:=hj
  have hle(i:Fin m):u i≤∑i,u i:=Finset.single_le_sum (fun i _=>Nat.zero_le _) (Finset.mem_univ i)
  have hj1:u j=1:=by have H:=hle j;omega
  refine ⟨j,fun i=>?_⟩
  by_cases h:i=j
  · simp[h,hj1]
  · have hsum:∑s ∈ (Finset.univ.erase j),u s=0:=by
      have H:=Finset.sum_erase_add (s:=Finset.univ) u (Finset.mem_univ j)
      omega
    have H:=Finset.single_le_sum (s:=Finset.univ.erase j) (f:=u) (fun i _=>Nat.zero_le _) (by simp[h] : i∈Finset.univ.erase j)
    simp[h]
    omega

theorem rankOne_length_ge_four {m r:ℕ}{A:Fin r→Fin m→ℤ}{k:Fin m→ℤ}
    (h:rankOneLattice A k)(hk:∃i,k i≠0)(hone:∃j,∀i,A j i=1)
    (hd:Function.Injective (fun i j=>A j i)):
    Even (relationLength k)∧4≤relationLength k:=by
  classical
  obtain ⟨j,hj⟩:=hone
  have hsum:∑i,k i=0:=by simpa[hj] using generator_relation h j
  obtain ⟨hpn,hL⟩:=relationLength_balance k hsum
  constructor
  · exact ⟨∑i,(k i).toNat,by omega⟩
  · by_contra! hBad
    have hLpos:0<relationLength k:=by
      obtain ⟨i,hi⟩:=hk
      have hh:(k i).natAbs≤relationLength k:=Finset.single_le_sum (f:=fun j=>(k j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hp:∑i,(k i).toNat=1:=by omega
    have hn:∑i,(-k i).toNat=1:=by omega
    obtain ⟨a,ha⟩:=nat_sum_one_single _ hp
    obtain ⟨b,hb⟩:=nat_sum_one_single _ hn
    have hab:a≠b:=by
      intro h'
      have h₁:=ha a
      have h₂:=hb a
      simp[h'] at h₁ h₂
      omega
    have hk'(i:Fin m):k i=(if i=a then (1:ℤ) else 0)-(if i=b then (1:ℤ) else 0):=by
      have h₁:=ha i
      have h₂:=hb i
      split_ifs at * <;> omega
    have hEq: (fun j=>A j a)=(fun j=>A j b):=by
      funext j'
      have H:=generator_relation h j'
      simp_rw[hk',sub_mul,Finset.sum_sub_distrib] at H
      simp[Finset.sum_ite_eq',eq_comm] at H
      linarith
    exact hab (hd hEq)

def characterRows {m d:ℕ}(n:Fin m→Fin d→ℤ):Fin (d+1)→Fin m→ℤ:=
  Fin.cons (fun _=>1) (fun j i=>n i j)

theorem characterRows_distinct {m d:ℕ}{n:Fin m→Fin d→ℤ}(hn:Function.Injective n):
    Function.Injective (fun i j=>characterRows n j i):=by
  intro a b h
  apply hn
  funext j
  exact congrFun h j.succ

/-- The literal rank-one conclusion of Lemma 2.1 for true integer
frequency vectors and their real common-phase and translation orbit. -/
theorem actual_lemma21 {m d:ℕ}(n:Fin m→Fin d→ℤ)(hn:Function.Injective n)
    (k:Fin m→ℤ)(hk:∃i,k i≠0)(h:rankOneLattice (characterRows n) k):
    Even (relationLength k)∧4≤relationLength k∧
    IsGreatest (truePhaseGuarantee (characterRows n)) (cos (π/relationLength k))∧
    ∀φ:Fin m→ℝ,relationDot k φ=π→
      (∃x:Fin m→ℝ,multiPhaseOrbit (characterRows n) φ x∧
        cosineWeight (relationWeight k) x=cos (π/relationLength k))∧
      ∀x:Fin m→ℝ,multiPhaseOrbit (characterRows n) φ x→
        cosineWeight (relationWeight k) x≤cos (π/relationLength k)∧
        (cosineWeight (relationWeight k) x=cos (π/relationLength k)→
          (∀i,k i≠0→phaseCongruent (x i) (angleSign (k i)*(π/relationLength k)))∨
          (∀i,k i≠0→phaseCongruent (x i) (-(angleSign (k i)*(π/relationLength k))))) :=by
  have hL:=rankOne_length_ge_four h hk ⟨0,by simp[characterRows]⟩ (characterRows_distinct hn)
  obtain ⟨φ,hφ⟩:=rankOne_rhs_surjective h hk π
  refine ⟨hL.1,hL.2,(actual_rankOne_true_rigid h hL.2 φ hφ).1,?_⟩
  intro φ hφ
  exact (actual_rankOne_true_rigid h hL.2 φ hφ).2

end
end R533.Actual
