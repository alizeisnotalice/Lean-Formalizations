module
public import R533.ActualMissingQuantitative

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section

def fourRowGcd (k:Fin 4→ℤ):ℕ:=
  Nat.gcd (k 0).natAbs (Nat.gcd (k 1).natAbs (Nat.gcd (k 2).natAbs (k 3).natAbs))

theorem fourRowGcd_dvd (k:Fin 4→ℤ)(i:Fin 4):(fourRowGcd k:ℤ)∣k i:=by
  apply Int.natCast_dvd.mpr
  unfold fourRowGcd
  fin_cases i
  · exact Nat.gcd_dvd_left _ _
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))

theorem shortest_four_primitive {n k:Fin 4→ℤ}(hk:shortestAffineRelation n k):fourRowGcd k=1:=by
  let G:=fourRowGcd k
  have hG:0<G:=by
    by_contra! h
    obtain ⟨i,hi⟩:=hk.2.1
    have hd:=fourRowGcd_dvd k i
    have he:G=0:=by omega
    change (G:ℤ)∣k i at hd
    rw[he,Nat.cast_zero,zero_dvd_iff] at hd
    exact hi hd
  by_contra! hne
  have hG2:2≤G:=by omega
  choose u hu using fun i=>fourRowGcd_dvd k i
  have hK:k=(fun i=>(G:ℤ)*u i):=funext hu
  have hNU:∃i,u i≠0:=by
    obtain ⟨i,hi⟩:=hk.2.1
    exact ⟨i,fun h=>hi (by rw[hu i,h,mul_zero])⟩
  have hrel:affineRelation n u:=by
    have h:=hk.1
    rw[hK] at h
    unfold affineRelation at h ⊢
    simp only[←Finset.mul_sum,mul_assoc] at h
    have hg0:(G:ℤ)≠0:=by exact_mod_cast hG.ne'
    exact ⟨(mul_eq_zero.mp h.1).resolve_left hg0,(mul_eq_zero.mp h.2).resolve_left hg0⟩
  have hL:=hk.2.2 u hrel hNU
  rw[hK,relationLength_scale,Int.natAbs_natCast] at hL
  have hL0:=relationLength_pos hNU
  have H:=Nat.mul_le_mul_right (relationLength u) hG2
  omega

def supportingTripleGcd (A B H:ℕ)(j:Fin 4):ℕ:=
  ![Nat.gcd (H-B) (Nat.gcd (H-A) (B-A)),Nat.gcd (H-B) (Nat.gcd H B),
    Nat.gcd (H-A) (Nat.gcd H A),Nat.gcd (B-A) (Nat.gcd B A)] j

/-- Literal supporting triple gcd formula from the integral lattice basis.
The missing coordinate of every integral relation is exactly a multiple
of the positive second row coefficient. -/
theorem missing_support_gcd {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(hk:shortestAffineRelation (fourTuple A B H) k)
    (hB:affineBasis (fourTuple A B H) k b)(j:Fin 4)(hj:k j=0){g:ℤ}(hg:0<g)(hb:b j=g):
    g.toNat=supportingTripleGcd A B H j:=by
  have hPrim:=shortest_four_primitive hk
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=normalized_four_abs_minors hn hB
  have hgN:g.natAbs=g.toNat:=by omega
  have habs(i:Fin 4):(pairMinor k b i j).natAbs=(k i).natAbs*g.toNat:=by
    unfold pairMinor
    rw[hj,hb,zero_mul,sub_zero,Int.natAbs_mul,hgN]
  have hswap(i:Fin 4):(pairMinor k b j i).natAbs=(k i).natAbs*g.toNat:=by
    have H:pairMinor k b j i= -pairMinor k b i j:=by unfold pairMinor;ring
    rw[H,Int.natAbs_neg,habs]
  change g.toNat=supportingTripleGcd A B H j
  fin_cases j
  · have H1:=hswap 1
    have H2:=hswap 2
    have H3:=hswap 3
    change k 0=0 at hj
    change (pairMinor k b 0 1).natAbs=(k 1).natAbs*g.toNat at H1
    change (pairMinor k b 0 2).natAbs=(k 2).natAbs*g.toNat at H2
    change (pairMinor k b 0 3).natAbs=(k 3).natAbs*g.toNat at H3
    rw[h01] at H1
    rw[h02] at H2
    rw[h03] at H3
    change g.toNat=Nat.gcd (H-B) (Nat.gcd (H-A) (B-A))
    rw[H1,H2,H3,Nat.gcd_mul_right,Nat.gcd_mul_right]
    unfold fourRowGcd at hPrim
    rw[hj,Int.natAbs_zero,Nat.gcd_zero_left] at hPrim
    rw[hPrim,one_mul]
  · have H0:=habs 0
    have H2:=hswap 2
    have H3:=hswap 3
    change k 1=0 at hj
    change (pairMinor k b 0 1).natAbs=(k 0).natAbs*g.toNat at H0
    change (pairMinor k b 1 2).natAbs=(k 2).natAbs*g.toNat at H2
    change (pairMinor k b 1 3).natAbs=(k 3).natAbs*g.toNat at H3
    rw[h01] at H0
    rw[h12] at H2
    rw[h13] at H3
    change g.toNat=Nat.gcd (H-B) (Nat.gcd H B)
    rw[H0,H2,H3,Nat.gcd_mul_right,Nat.gcd_mul_right]
    unfold fourRowGcd at hPrim
    rw[hj,Int.natAbs_zero,Nat.gcd_zero_left] at hPrim
    rw[hPrim,one_mul]
  · have H0:=habs 0
    have H1:=habs 1
    have H3:=hswap 3
    change k 2=0 at hj
    change (pairMinor k b 0 2).natAbs=(k 0).natAbs*g.toNat at H0
    change (pairMinor k b 1 2).natAbs=(k 1).natAbs*g.toNat at H1
    change (pairMinor k b 2 3).natAbs=(k 3).natAbs*g.toNat at H3
    rw[h02] at H0
    rw[h12] at H1
    rw[h23] at H3
    change g.toNat=Nat.gcd (H-A) (Nat.gcd H A)
    rw[H0,H1,H3,Nat.gcd_mul_right,Nat.gcd_mul_right]
    unfold fourRowGcd at hPrim
    rw[hj,Int.natAbs_zero,Nat.gcd_zero_left] at hPrim
    rw[hPrim,one_mul]
  · have H0:=habs 0
    have H1:=habs 1
    have H2:=habs 2
    change k 3=0 at hj
    change (pairMinor k b 0 3).natAbs=(k 0).natAbs*g.toNat at H0
    change (pairMinor k b 1 3).natAbs=(k 1).natAbs*g.toNat at H1
    change (pairMinor k b 2 3).natAbs=(k 2).natAbs*g.toNat at H2
    rw[h03] at H0
    rw[h13] at H1
    rw[h23] at H2
    change g.toNat=Nat.gcd (B-A) (Nat.gcd B A)
    rw[H0,H1,H2,Nat.gcd_mul_right,Nat.gcd_mul_right]
    unfold fourRowGcd at hPrim
    rw[hj,Int.natAbs_zero,Nat.gcd_zero_right] at hPrim
    rw[hPrim,one_mul]

theorem missing_coordinate_relation_image {m:ℕ}{n k b:Fin m→ℤ}(hB:affineBasis n k b)
    (j:Fin m)(hj:k j=0){g:ℤ}(hb:b j=g):
    Set.range (fun u:{u:Fin m→ℤ//affineRelation n u}=>u.val j)=Set.range (fun q:ℤ=>g*q):=by
  ext r
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨p,q,hq⟩:=(hB.1 u.val).1 u.property
    refine ⟨q,?_⟩
    change g*q=u.val j
    rw[hq j,hj,hb,mul_zero,zero_add,mul_comm]
  · rintro ⟨q,rfl⟩
    let u:Fin m→ℤ:=fun i=>q*b i
    have hU:affineRelation n u:=(hB.1 u).2 ⟨0,q,fun i=>by simp[u]⟩
    exact ⟨⟨u,hU⟩,by change q*b j=g*q;rw[hb,mul_comm]⟩

end
end R533.Actual
