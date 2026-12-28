module
public import R533.ActualApproachBounds

@[expose] public section
namespace R533.Actual
open Real Set Filter Finset
open scoped BigOperators Topology
noncomputable section

def fullSupportFamilyRow (j:ℕ):Fin 4→ℤ:=![(j:ℤ)-1,1-(j:ℤ),-1,1]

theorem fullSupportFamily_norm {j M:ℕ}(hj:2≤j)(hM:2≤M):
    normalizedTuple 1 M (M+j-1):=by
  unfold normalizedTuple
  simp
  omega

theorem fullSupportFamily_row_length {j:ℕ}(hj:2≤j):relationLength (fullSupportFamilyRow j)=2*j:=by
  unfold relationLength fullSupportFamilyRow
  rw[Fin.sum_univ_four]
  simp
  have hj':(1:ℤ)≤j:=by omega
  have h1:((j:ℤ)-1).natAbs=j-1:=by omega
  have h2:(1-(j:ℤ)).natAbs=j-1:=by omega
  rw[h1,h2]
  omega

theorem fullSupportFamily_row_support {j:ℕ}(hj:2≤j):∀i,fullSupportFamilyRow j i≠0:=by
  intro i
  fin_cases i <;> simp[fullSupportFamilyRow] <;> omega

theorem fullSupportFamily_relation {j M:ℕ}(hj:2≤j):
    affineRelation (fourTuple 1 M (M+j-1)) (fullSupportFamilyRow j):=by
  unfold affineRelation fullSupportFamilyRow fourTuple
  rw[Fin.sum_univ_four,Fin.sum_univ_four]
  change ((j:ℤ)-1)+(1-(j:ℤ))+(-1)+1=0 ∧
    ((j:ℤ)-1)*0+(1-(j:ℤ))*1+(-1)*(M:ℤ)+1*((M+j-1:ℕ):ℤ)=0
  constructor
  · ring
  · rw[Nat.cast_sub (by omega)]
    push_cast
    ring

theorem relation_row_coordinate_abs_le {m:ℕ}(k:Fin m→ℤ)(i:Fin m):
    |k i|≤(relationLength k:ℤ):=by
  have h: (k i).natAbs≤relationLength k:=Finset.single_le_sum
    (f:=fun j=>(k j).natAbs) (fun _ _=>Nat.zero_le _) (mem_univ i)
  rw[Int.abs_eq_natAbs]
  exact_mod_cast h

theorem fullSupportFamily_shortest {j M:ℕ}(hj:2≤j)(hM:2*j*j<M):
    shortestAffineRelation (fourTuple 1 M (M+j-1)) (fullSupportFamilyRow j):=by
  refine ⟨fullSupportFamily_relation hj,⟨0,fullSupportFamily_row_support hj 0⟩,?_⟩
  intro u hu hnu
  rw[fullSupportFamily_row_length hj]
  by_contra! H
  have huBound(i:Fin 4): |u i|≤(2*j:ℤ):=by
    have h:=relation_row_coordinate_abs_le u i
    omega
  obtain ⟨hu1,hu2⟩:=hu
  unfold fourTuple at hu2
  rw[Fin.sum_univ_four] at hu1 hu2
  simp at hu2
  rw[Nat.cast_sub (by omega)] at hu2
  push_cast at hu2
  have he:(M:ℤ)*(u 2+u 3)= -(u 1+((j:ℤ)-1)*u 3):=by linear_combination hu2
  have hSmall:|(u 1+((j:ℤ)-1)*u 3)|≤(2*j*j:ℤ):=by
    calc
      _≤|u 1|+|((j:ℤ)-1)*u 3|:=abs_add_le ..
      _≤2*j+((j:ℤ)-1)*(2*j):=by
        rw[abs_mul,abs_of_nonneg (by omega : 0≤(j:ℤ)-1)]
        exact add_le_add (huBound 1) (mul_le_mul_of_nonneg_left (huBound 3) (by omega))
      _=_:=by ring
  have hsum:u 2+u 3=0:=by
    by_contra! h
    have happ:1≤|u 2+u 3|:=by rw[abs_eq_max_neg];omega
    have hM0:0≤(M:ℤ):=by positivity
    have hBig:(M:ℤ)≤|(M:ℤ)*(u 2+u 3)|:=by
      rw[abs_mul,abs_of_nonneg hM0]
      nlinarith[mul_le_mul_of_nonneg_left happ hM0]
    rw[he,abs_neg] at hBig
    have hh:(2*j*j:ℤ)<M:=by exact_mod_cast hM
    omega
  have hu1' : u 1=(1-(j:ℤ))*u 3:=by rw[hsum,mul_zero] at he;nlinarith
  have hu0':u 0=((j:ℤ)-1)*u 3:=by linarith
  have hEq:u=fun i=>u 3*fullSupportFamilyRow j i:=by
    funext i
    fin_cases i <;> simp[fullSupportFamilyRow] <;> nlinarith
  have h3:u 3≠0:=by
    intro hz
    obtain ⟨i,hi⟩:=hnu
    have h:=congrArg (fun v:Fin 4→ℤ=>v i) hEq
    change u i=u 3*fullSupportFamilyRow j i at h
    rw[hz,zero_mul] at h
    exact hi h
  have hL:1≤(u 3).natAbs:=by omega
  rw[hEq,relationLength_scale,fullSupportFamily_row_length hj] at H
  have hL':2*j≤(u 3).natAbs*(2*j):=by nlinarith
  omega

theorem growingFamily_norm {M:ℕ}(hM:2≤M):normalizedTuple 1 M (M^2):=by
  unfold normalizedTuple
  simp
  constructor
  · omega
  constructor <;> nlinarith

theorem growingFamily_shortest_length {M B:ℕ}(hM:B+2≤M)
    {k:Fin 4→ℤ}(hk:shortestAffineRelation (fourTuple 1 M (M^2)) k):
    B<relationLength k:=by
  by_contra! H
  have hb(i:Fin 4):|k i|≤(B:ℤ):=(relation_row_coordinate_abs_le k i).trans (by exact_mod_cast H)
  obtain ⟨h1,h2⟩:=hk.1
  unfold fourTuple at h2
  rw[Fin.sum_univ_four] at h1 h2
  simp at h2
  push_cast at h2
  have he:(M:ℤ)^2*k 3= -(k 1+(M:ℤ)*k 2):=by linear_combination h2
  have hM0:0≤(M:ℤ):=by positivity
  have hB:(B:ℤ)+2≤M:=by exact_mod_cast hM
  have h3:k 3=0:=by
    by_contra! hz
    have ha:1≤|k 3|:=by rw[abs_eq_max_neg];omega
    have hBig:(M:ℤ)^2≤|(M:ℤ)^2*k 3|:=by
      rw[abs_mul,abs_of_nonneg (sq_nonneg _)]
      nlinarith[mul_le_mul_of_nonneg_left ha (sq_nonneg (M:ℤ))]
    have hSmall:|k 1+(M:ℤ)*k 2|≤B+(M:ℤ)*B:=by
      calc
        _≤|k 1|+|(M:ℤ)*k 2|:=abs_add_le ..
        _≤_:=by rw[abs_mul,abs_of_nonneg hM0];exact add_le_add (hb 1) (mul_le_mul_of_nonneg_left (hb 2) hM0)
    rw[he,abs_neg] at hBig
    have hbad:(B:ℤ)+M*B<(M:ℤ)^2:=by
      nlinarith[mul_le_mul_of_nonneg_right hB hM0]
    exact (not_le_of_gt hbad) (hBig.trans hSmall)
  have h2':k 2=0:=by
    by_contra! hz
    have ha:1≤|k 2|:=by rw[abs_eq_max_neg];omega
    have hBig:(M:ℤ)≤|(M:ℤ)*k 2|:=by
      rw[abs_mul,abs_of_nonneg hM0]
      nlinarith[mul_le_mul_of_nonneg_left ha hM0]
    have he':(M:ℤ)*k 2= -k 1:=by rw[h3,mul_zero] at he;linarith
    rw[he',abs_neg] at hBig
    have hsmall:=hb 1
    omega
  have h1':k 1=0:=by rw[h3,h2'] at he;simp at he;omega
  have h0':k 0=0:=by linarith
  obtain ⟨i,hi⟩:=hk.2.1
  fin_cases i <;> simp_all

end
end R533.Actual
