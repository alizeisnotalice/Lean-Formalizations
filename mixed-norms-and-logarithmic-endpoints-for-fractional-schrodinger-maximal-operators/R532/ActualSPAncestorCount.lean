module
public import R532.ActualSPPorousLevels
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spNodeSet_shift (M:ℕ)(S:Finset ℕ)(k l:ℕ):
    wwNodeSet M (wwNodeSet M S k) l=wwNodeSet M S (k+l):=by
  unfold wwNodeSet
  rw [Finset.image_image]
  congr 1
  funext i
  change (i/M^k)/M^l=i/M^(k+l)
  rw [Nat.div_div_eq_div_mul,pow_add]

theorem spProfile_shift {T N k:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e):
    spProfile T (N-k) (wwNodeSet (2^T) S k) (fun j=>b (k+j)) (fun j=>e (k+j)):=by
  intro j hj
  have hk:j+k<N:=by omega
  obtain ⟨hb,he,hReg⟩:=hP (k+j) (by omega)
  refine ⟨hb,he,?_⟩
  intro p hp
  rw [spNodeSet_shift,←Nat.add_assoc] at hp
  rw [spNodeSet_shift]
  exact hReg p hp

theorem spProfile_leaf_count {T N:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e):∀k≤ N,∀p∈wwNodeSet (2^T) S k,
      (S.filter (fun i=>i/(2^T)^k=p)).card=2^(∑j∈Finset.range k,b j):=by
  let M:=2^T
  intro k
  induction k with
  |zero=>
    intro hk p hp
    rw [wwNodeSet_zero] at hp
    have hEq:S.filter (fun i=>i/(2^T)^0=p)={p}:=by
      ext i
      simp only [pow_zero,Nat.div_one,Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hp,h⟩⟩
    rw [hEq,Finset.card_singleton,Finset.sum_range_zero,pow_zero]
  |succ k ih=>
    intro hk p hp
    let R:=S.filter (fun i=>i/M^(k+1)=p)
    let J:=(wwNodeSet M S k).filter (fun i=>i/M=p)
    let f(i:ℕ):ℕ:=i/M^k
    have hIm:R.image f=J:=by
      ext j
      constructor
      · intro hj
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
        obtain ⟨hiS,hiP⟩:=Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hiS,by rw [←wwNode_parent_eq];exact hiP⟩
      · intro hj
        obtain ⟨hjS,hjP⟩:=Finset.mem_filter.mp hj
        obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hjS
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by rw [wwNode_parent_eq,he];exact hjP⟩,he⟩
    have hFib(j:ℕ)(hj:j∈J):(R.filter (fun i=>f i=j)).card=2^(∑l∈Finset.range k,b l):=by
      obtain ⟨hjS,hjP⟩:=Finset.mem_filter.mp hj
      have he:R.filter (fun i=>f i=j)=S.filter (fun i=>i/M^k=j):=by
        ext i
        simp only [R,Finset.mem_filter]
        constructor
        · rintro ⟨⟨hi,_⟩,h⟩;exact ⟨hi,h⟩
        · rintro ⟨hi,hij⟩;exact ⟨⟨hi,by rw [wwNode_parent_eq];change f i/M=p;change f i=j at hij;rw [hij];exact hjP⟩,hij⟩
      rw [he];exact ih (by omega) j hjS
    have hJ:J.card=2^(b k):=((hP k (by omega)).2.2 p hp).2.2.1
    change R.card=_
    rw [Finset.card_eq_sum_card_image f R,hIm,Finset.sum_const_nat hFib,hJ,Finset.sum_range_succ,pow_add,Nat.mul_comm]

def spDescAt (M:ℕ)(S:Finset ℕ)(k l p:ℕ):Finset ℕ:=
  (wwNodeSet M S k).filter (fun i=>i/M^(l-k)=p)

theorem spDescAt_count {T N k l p:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hkl:k≤ l)(hl:l≤ N)(hp:p∈wwNodeSet (2^T) S l):
    (spDescAt (2^T) S k l p).card=2^(∑j∈Finset.Ico k l,b j):=by
  have hShift:=spProfile_shift (k:=k) hP
  have hp':p∈wwNodeSet (2^T) (wwNodeSet (2^T) S k) (l-k):=by
    rw [spNodeSet_shift,Nat.add_sub_of_le hkl]
    exact hp
  have H:=spProfile_leaf_count hShift (l-k) (by omega) p hp'
  change (spDescAt (2^T) S k l p).card=2^(∑j∈Finset.range (l-k),b (k+j)) at H
  rw [Finset.sum_Ico_eq_sum_range]
  simpa only [Nat.add_comm] using H

theorem spDescAt_nonempty {T N k l p:ℕ}{S:Finset ℕ}{b e:ℕ→ℕ}
    (hP:spProfile T N S b e)(hkl:k≤ l)(hl:l≤ N)(hp:p∈wwNodeSet (2^T) S l):
    (spDescAt (2^T) S k l p).Nonempty:=by
  apply Finset.card_pos.mp
  rw [spDescAt_count hP hkl hl hp]
  positivity

theorem spAncestor_compose (M:ℕ){k l m:ℕ}(hkl:k≤ l)(hlm:l≤ m)(x:ℕ):
    (x/M^(l-k))/M^(m-l)=x/M^(m-k):=by rw [Nat.div_div_eq_div_mul,←pow_add,show l-k+(m-l)=m-k by omega]

theorem spDescAt_trans {M:ℕ}{S:Finset ℕ}{k l m p q x:ℕ}(hkl:k≤ l)(hlm:l≤ m)
    (hx:x∈spDescAt M S k l q)(hq:q∈spDescAt M S l m p):
    x∈spDescAt M S k m p:=by
  obtain ⟨hxS,hxP⟩:=Finset.mem_filter.mp hx
  obtain ⟨hqS,hqP⟩:=Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hxS,by rw [←spAncestor_compose M hkl hlm,hxP,hqP]⟩

end
end R532
