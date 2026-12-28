module
public import R533.ActualShortestLattice

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def pairMinor {m:ℕ}(k b:Fin m→ℤ)(i j:Fin m):ℤ:=k i*b j-k j*b i

theorem affineBasis_minor_invariant {m:ℕ}{n k b K B:Fin m→ℤ}
    (h:affineBasis n k b)(H:affineBasis n K B):
    ∃s:ℤ,s.natAbs=1∧∀i j,pairMinor k b i j=s*pairMinor K B i j:=by
  obtain ⟨p,q,hk⟩:=(H.1 k).1 (twoRows_are_relations h.1).1
  obtain ⟨u,v,hb⟩:=(H.1 b).1 (twoRows_are_relations h.1).2
  obtain ⟨x,y,hK⟩:=(h.1 K).1 (twoRows_are_relations H.1).1
  obtain ⟨z,w,hB⟩:=(h.1 B).1 (twoRows_are_relations H.1).2
  have h1(i:Fin m):(x*p+y*u-1)*K i+(x*q+y*v)*B i=0:=by
    linear_combination -(hK i)-x*(hk i)-y*(hb i)
  have h2(i:Fin m):(z*p+w*u)*K i+(z*q+w*v-1)*B i=0:=by
    linear_combination -(hB i)-z*(hk i)-w*(hb i)
  obtain ⟨h11,h12⟩:=H.2 _ _ h1
  obtain ⟨h21,h22⟩:=H.2 _ _ h2
  have hd:(p*v-q*u)*(x*w-y*z)=1:=by
    linear_combination (z*q+w*v)*h11+h22-h12*(z*p+w*u)
  have ha:=congrArg Int.natAbs hd
  rw[Int.natAbs_mul] at ha
  have hn:(p*v-q*u).natAbs=1:=Nat.dvd_one.mp ⟨(x*w-y*z).natAbs,ha.symm⟩
  refine ⟨p*v-q*u,hn,fun i j=>?_⟩
  unfold pairMinor
  rw[hk i,hk j,hb i,hb j]
  ring

theorem normalized_four_abs_minors {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b):
    (pairMinor k b 0 1).natAbs=H-B∧(pairMinor k b 0 2).natAbs=H-A∧
    (pairMinor k b 0 3).natAbs=B-A∧(pairMinor k b 1 2).natAbs=H∧
    (pairMinor k b 1 3).natAbs=B∧(pairMinor k b 2 3).natAbs=A:=by
  obtain ⟨K,B',hB,hpat⟩:=normalized_four_basis_minors_exists hn
  obtain ⟨s,hs,hmin⟩:=affineBasis_minor_invariant h hB
  have he(i j:Fin 4):(pairMinor k b i j).natAbs=(pairMinor K B' i j).natAbs:=by
    rw[hmin,Int.natAbs_mul,hs,one_mul]
  unfold fourMinorPattern at hpat
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=hpat
  have hAB:=hn.2.1
  have hBH:=hn.2.2.1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw[he 0 1,show pairMinor K B' 0 1=(H:ℤ)-B from h01];omega
  · rw[he 0 2,show pairMinor K B' 0 2=(A:ℤ)-H from h02];omega
  · rw[he 0 3,show pairMinor K B' 0 3=(B:ℤ)-A from h03];omega
  · rw[he 1 2,show pairMinor K B' 1 2=(H:ℤ) from h12];simp
  · rw[he 1 3,show pairMinor K B' 1 3=-(B:ℤ) from h13];simp
  · rw[he 2 3,show pairMinor K B' 2 3=(A:ℤ) from h23];simp

theorem relationLength_coordinate_half {m:ℕ}{k:Fin m→ℤ}(h:∑i,k i=0)(i:Fin m):
    (k i).natAbs≤relationLength k/2:=by
  obtain ⟨hp,hL⟩:=relationLength_balance k h
  have h₁:(k i).toNat≤∑j,(k j).toNat:=Finset.single_le_sum (f:=fun j=>(k j).toNat) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have h₂:(-k i).toNat≤∑j,(-k j).toNat:=Finset.single_le_sum (f:=fun j=>(-k j).toNat) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  by_cases hs:0≤k i <;> omega

theorem normalized_four_HD_lower {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b):
    (H:ℝ)≤(relationLength k:ℝ)*transverseDistance k b/2:=by
  have hK:=affineBasis_first_nonzero h
  obtain ⟨lam,_,hD,_,_,_⟩:=transverseDistance_dual k b hK
  have hMin: (pairMinor k b 1 2).natAbs=H:=(normalized_four_abs_minors hn h).2.2.2.1
  let r:Fin 4→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  have hE: ((pairMinor k b 1 2:ℤ):ℝ)=(k 1:ℝ)*r 2-(k 2:ℝ)*r 1:=by
    unfold pairMinor r
    push_cast
    ring
  have hHalf(i:Fin 4):|(k i:ℝ)|≤(relationLength k:ℝ)/2:=by
    rw[←natAbs_real]
    have he:=relationLength_coordinate_half (twoRows_are_relations h.1).1.1 i
    have hi:2*(k i).natAbs≤relationLength k:=by omega
    have hi':(2:ℝ)*(k i).natAbs≤relationLength k:=by exact_mod_cast hi
    linarith
  have hsum:|r 2|+|r 1|≤rowDistance k b lam:=by
    unfold rowDistance r
    rw[Fin.sum_univ_four]
    have h0:=abs_nonneg ((b 0:ℝ)-lam*(k 0:ℝ))
    have h3:=abs_nonneg ((b 3:ℝ)-lam*(k 3:ℝ))
    linarith
  calc
    (H:ℝ)=|(k 1:ℝ)*r 2-(k 2:ℝ)*r 1|:=by rw[←hE,←natAbs_real,hMin]
    _≤|(k 1:ℝ)| * |r 2|+|(k 2:ℝ)| * |r 1|:=by rw[←abs_mul,←abs_mul];exact abs_sub _ _
    _≤(relationLength k:ℝ)/2* |r 2|+(relationLength k:ℝ)/2* |r 1|:=
      add_le_add (mul_le_mul_of_nonneg_right (hHalf 1) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hHalf 2) (abs_nonneg _))
    _=(relationLength k:ℝ)/2*(|r 2|+|r 1|):=by ring
    _≤(relationLength k:ℝ)/2*transverseDistance k b:=by rw[←hD];exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _=_:=by ring

end
end R533.Actual
