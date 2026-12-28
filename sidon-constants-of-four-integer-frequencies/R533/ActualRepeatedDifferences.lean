module
public import R533.ActualApproachBounds

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def repeatedDifference {m:ℕ}(n:Fin m → ℤ):Prop:=
  ∃i j p q:Fin m,n i<n j∧n p<n q∧n j-n i=n q-n p∧(i≠p∨j≠q)

theorem nat_sum_two_pair {m:ℕ}(u:Fin m → ℕ)(hu:∑i,u i=2):
    ∃a b:Fin m,∀i,u i=(if i=a then 1 else 0)+(if i=b then 1 else 0):=by
  classical
  have hN:∃i,u i≠0:=by
    by_contra! h
    simp[h] at hu
  obtain ⟨a,ha⟩:=hN
  let v:Fin m → ℕ:=fun i=>u i-(if i=a then 1 else 0)
  have hv(i:Fin m):u i=v i+(if i=a then 1 else 0):=by
    unfold v
    by_cases hi:i=a
    · simp[hi];omega
    · simp[hi]
  have hsum:∑i,v i=1:=by
    have H:∑i,u i=(∑i,v i)+(∑i:Fin m,if i=a then 1 else 0):=by simp_rw[hv,Finset.sum_add_distrib]
    simp at H
    omega
  obtain ⟨b,hb⟩:=nat_sum_one_single v hsum
  refine ⟨a,b,fun i=>?_⟩
  rw[hv,hb]
  omega

theorem length_four_repeated {m:ℕ}{n k:Fin m → ℤ}(hn:Function.Injective n)
    (hk:affineRelation n k)(hl:relationLength k=4):repeatedDifference n:=by
  obtain ⟨hpn,hL⟩:=relationLength_balance k hk.1
  have hp:∑i,(k i).toNat=2:=by omega
  have hq:∑i,(-k i).toNat=2:=by omega
  obtain ⟨a,b,hab⟩:=nat_sum_two_pair _ hp
  obtain ⟨c,d,hcd⟩:=nat_sum_two_pair _ hq
  have hDisj:(a≠c∧a≠d)∧(b≠c∧b≠d):=by
    constructor <;> constructor
    · intro h
      have h1:=hab a;have h2:=hcd a
      simp[h] at h1 h2
      split_ifs at * <;> omega
    · intro h
      have h1:=hab a;have h2:=hcd a
      simp[h] at h1 h2
      split_ifs at * <;> omega
    · intro h
      have h1:=hab b;have h2:=hcd b
      simp[h] at h1 h2
      split_ifs at * <;> omega
    · intro h
      have h1:=hab b;have h2:=hcd b
      simp[h] at h1 h2
      split_ifs at * <;> omega
  have hk'(i:Fin m):k i=
    ((if i=a then 1 else 0)+(if i=b then 1 else 0):ℤ)-
    ((if i=c then 1 else 0)+(if i=d then 1 else 0):ℤ):=by
      have h1:=hab i;have h2:=hcd i
      split_ifs at * <;> omega
  have hSum:n a+n b=n c+n d:=by
    have H:=hk.2
    simp_rw[hk',sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at H
    simp at H
    omega
  have hne:n a≠n c:=fun h=>hDisj.1.1 (hn h)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨a,c,d,b,h,by omega,by omega,Or.inl hDisj.1.2⟩
  · refine ⟨c,a,b,d,h,by omega,by omega,Or.inl hDisj.2.1.symm⟩

theorem repeated_has_length_four {m:ℕ}{n:Fin m → ℤ}(hn:Function.Injective n)
    (h:repeatedDifference n):∃k,affineRelation n k∧(∃i,k i≠0)∧relationLength k=4:=by
  classical
  obtain ⟨i,j,p,q,hij,hpq,he,hne⟩:=h
  let k:Fin m → ℤ:=Pi.single j 1+Pi.single p 1-Pi.single i 1-Pi.single q 1
  have hRel:affineRelation n k:=by
    constructor
    · simp[k,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    · simp only[k,Pi.sub_apply,Pi.add_apply,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      rw[←dotProduct,←dotProduct,←dotProduct,←dotProduct,single_dotProduct,single_dotProduct,single_dotProduct,single_dotProduct]
      omega
  have hjq:j≠q:=by
    intro h
    have hnp:n i=n p:=by rw[h] at he;omega
    exact hne.elim (fun h'=>h' (hn hnp)) (fun h'=>h' h)
  have hji:j≠i:=by intro h;subst j;omega
  have hK:∃a,k a≠0:=by
    refine ⟨j,?_⟩
    unfold k
    simp[hjq,hji,Pi.single_apply]
    split_ifs <;> omega
  have hUp:relationLength k≤4:=by
    unfold relationLength k
    calc
      _≤∑a:Fin m,(((Pi.single j (1:ℤ):Fin m → ℤ) a).natAbs+
          ((Pi.single p (1:ℤ):Fin m → ℤ) a).natAbs+
          ((Pi.single i (1:ℤ):Fin m → ℤ) a).natAbs+
          ((Pi.single q (1:ℤ):Fin m → ℤ) a).natAbs):=by
        apply Finset.sum_le_sum
        intro a _
        simp only[Pi.sub_apply,Pi.add_apply]
        omega
      _=4:=by
        simp only[Finset.sum_add_distrib]
        simp[Pi.single_apply,apply_ite Int.natAbs]
  have hLow:4≤relationLength k:=(affine_relation_length_ge_four hn hRel hK).2
  exact ⟨k,hRel,hK,le_antisymm hUp hLow⟩

theorem shortest_four_iff_repeated {m:ℕ}{n k:Fin m → ℤ}(hn:Function.Injective n)
    (hk:shortestAffineRelation n k):relationLength k=4↔repeatedDifference n:=by
  constructor
  · exact length_four_repeated hn hk.1
  · intro h
    obtain ⟨u,hu,hU,hL⟩:=repeated_has_length_four hn h
    have hh:=hk.2.2 u hu hU
    have hlow:4≤relationLength k:=(affine_relation_length_ge_four hn hk.1 hk.2.1).2
    omega

theorem actual_repeated_sidon_lower {A B H:ℕ}(hn:normalizedTuple A B H)
    (h:repeatedDifference (fourTuple A B H)):
    Real.sqrt 2≤sidonConstant (fourTuple A B H):=by
  obtain ⟨k,b,hk,hb⟩:=normalized_shortest_basis hn
  have hl:relationLength k=4:=(shortest_four_iff_repeated (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) hk).2 h
  have hD:=transverseDistance_pos k b hk.2.1 (affineBasis_not_proportional hb)
  have HC:= (actual_two_row_bound hn hb.1 (by omega) hD).2
  rw[hl, Nat.cast_ofNat, Real.cos_pi_div_four] at HC
  let c:=actualCL (oneDimensionalRows (fourTuple A B H))
  change c≤Real.sqrt 2/2 at HC
  have hc:0<c:=normalized_cL_positive hn
  rw[sidonConstant_inverse_actualCL (by decide :0<4) _ (fourTuple_injective hn.1 hn.2.1 hn.2.2.1)]
  change Real.sqrt 2≤c⁻¹
  rw[←one_div]
  apply (le_div_iff₀ hc).2
  nlinarith[Real.sq_sqrt (by norm_num : (0:ℝ)≤2),mul_le_mul_of_nonneg_left HC (Real.sqrt_nonneg 2)]
end
end R533.Actual
