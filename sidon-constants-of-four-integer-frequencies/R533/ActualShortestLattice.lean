module
public import R533.ActualFourLatticeBasis
public import R533.ActualLemma21

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def shortestAffineRelation {m:ℕ}(n k:Fin m → ℤ):Prop:=
  affineRelation n k∧(∃i,k i≠0)∧
    ∀u:Fin m → ℤ,affineRelation n u → (∃i,u i≠0) → relationLength k≤relationLength u

theorem relationLength_pos {m:ℕ}{k:Fin m → ℤ}(hk:∃i,k i≠0):0<relationLength k:=by
  obtain ⟨i,hi⟩:=hk
  have hh:(k i).natAbs≤relationLength k:=Finset.single_le_sum (f:=fun j=>(k j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem relationLength_scale {m:ℕ}(g:ℤ)(k:Fin m → ℤ):
    relationLength (fun i=>g*k i)=g.natAbs*relationLength k:=by
  unfold relationLength
  simp_rw[Int.natAbs_mul,←Finset.mul_sum]

theorem shortest_affine_exists {m:ℕ}(n:Fin m → ℤ)(hn:∃k,affineRelation n k∧∃i,k i≠0):
    ∃k,shortestAffineRelation n k:=by
  classical
  have he:∃d:ℕ,∃k:Fin m → ℤ,affineRelation n k∧(∃i,k i≠0)∧relationLength k=d:=by
    obtain ⟨k,hk,hnk⟩:=hn
    exact ⟨relationLength k,k,hk,hnk,rfl⟩
  obtain ⟨k,hk,hnk,hL⟩:=Nat.find_spec he
  refine ⟨k,hk,hnk,fun u hu hun=>?_⟩
  rw[hL]
  exact Nat.find_min' he ⟨u,hu,hun,rfl⟩

theorem shortest_completes_basis {m:ℕ}{n k b K:Fin m → ℤ}
    (h:affineBasis n k b)(hK:shortestAffineRelation n K):
    ∃B,affineBasis n K B:=by
  obtain ⟨p,q,hpq⟩:=(h.1 K).1 hK.1
  have hg:0<Int.gcd p q:=by
    by_contra! H
    have hzero:Int.gcd p q=0:=by omega
    have hp:=Int.gcd_dvd_left p q
    have hq:=Int.gcd_dvd_right p q
    rw[hzero,Int.natCast_zero,zero_dvd_iff] at hp hq
    obtain ⟨i,hi⟩:=hK.2.1
    exact hi (by rw[hpq i,hp,hq];ring)
  obtain ⟨g,P,Q,hg',hc,hP,hQ⟩:=Int.exists_gcd_one' hg
  have hgi:0<(g:ℤ):=by exact_mod_cast hg'
  let u:Fin m → ℤ:=fun i=>P*k i+Q*b i
  have hu:affineRelation n u:=(h.1 u).2 ⟨P,Q,fun _=>rfl⟩
  have hKeq:K=(fun i=>(g:ℤ)*u i):=by
    funext i
    rw[hpq,hP,hQ]
    unfold u
    ring
  have hnu:∃i,u i≠0:=by
    obtain ⟨i,hi⟩:=hK.2.1
    refine ⟨i,fun h0=>hi ?_⟩
    rw[hKeq]; simp[h0]
  have hLen:=hK.2.2 u hu hnu
  rw[hKeq,relationLength_scale,Int.natAbs_natCast] at hLen
  have hpLen:=relationLength_pos hnu
  have hg1:g=1:=by
    by_contra! H
    have hge:2≤g:=by omega
    have hh:=Nat.mul_le_mul_right (relationLength u) hge
    omega
  have hpq':Int.gcd p q=1:=by rw[hP,hQ,hg1];simpa using hc
  let s:=Int.gcdA p q
  let t:=Int.gcdB p q
  have hdet:p*s-q*(-t)=1:=by
    have H:=Int.gcd_eq_gcd_ab p q
    rw[hpq'] at H
    linear_combination -H
  have hB:=affineBasis_det_one h p q (-t) s hdet
  have he:(fun i=>p*k i+q*b i)=K:=by funext i;exact (hpq i).symm
  rw[he] at hB
  exact ⟨_,hB⟩

theorem normalized_shortest_basis {A B H:ℕ}(hn:normalizedTuple A B H):
    ∃k b:Fin 4 → ℤ,shortestAffineRelation (fourTuple A B H) k∧affineBasis (fourTuple A B H) k b:=by
  obtain ⟨K,BasisB,hB⟩:=normalized_four_basis_exists hn
  obtain ⟨k,hk⟩:=shortest_affine_exists (fourTuple A B H)
    ⟨K,(twoRows_are_relations hB.1).1,affineBasis_first_nonzero hB⟩
  obtain ⟨b,hb⟩:=shortest_completes_basis hB hk
  exact ⟨k,b,hk,hb⟩

theorem relationLength_real {m:ℕ}(k:Fin m → ℤ):(relationLength k:ℝ)=∑i,|(k i:ℝ)|:=by
  unfold relationLength
  push_cast
  simp_rw[natAbs_real]

theorem shortest_relation_D_ge_half {m:ℕ}{n k b:Fin m → ℤ}
    (hk:shortestAffineRelation n k)(hb:affineBasis n k b):
    (relationLength k:ℝ)/2≤transverseDistance k b:=by
  obtain ⟨lam,hmin⟩:=rowDistance_minimum k b hk.2.1
  let z:ℤ:=round lam
  have hz:|lam-(z:ℝ)|≤1/2:=by simpa[z,abs_sub_comm] using abs_sub_round lam
  let u:Fin m → ℤ:=fun i=>b i-z*k i
  have hu:affineRelation n u:=(hb.1 u).2 ⟨-z,1,fun i=>by unfold u;ring⟩
  have hnu:∃i,u i≠0:=by
    by_contra! h
    have H:=hb.2 (-z) 1 (fun i=>by have H:=h i;unfold u at H;linear_combination H)
    norm_num at H
  have hL:relationLength k≤relationLength u:=hk.2.2 u hu hnu
  have hbnd:(relationLength u:ℝ)≤rowDistance k b lam+(relationLength k:ℝ)/2:=by
    rw[relationLength_real,relationLength_real]
    calc
      _ ≤ ∑ i : Fin m, (|(b i:ℝ)-lam*(k i:ℝ)| + |lam-(z:ℝ)| * |(k i:ℝ)|) := by
        apply Finset.sum_le_sum
        intro i _
        have He:(u i:ℝ)=(b i:ℝ)-lam*(k i:ℝ)+(lam-(z:ℝ))*(k i:ℝ):=by
          unfold u
          push_cast
          ring
        rw[He,←abs_mul]
        exact abs_add_le _ _
      _≤_:=by
        rw[Finset.sum_add_distrib,←Finset.mul_sum]
        unfold rowDistance
        apply add_le_add le_rfl
        rw[div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (by simpa only[one_div] using hz) (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  have hD:rowDistance k b lam=transverseDistance k b:=hmin.csInf_eq.symm
  rw[hD] at hbnd
  have H:(relationLength k:ℝ)≤relationLength u:=by exact_mod_cast hL
  linarith

end
end R533.Actual
