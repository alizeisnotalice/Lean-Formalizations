module
public import R532.ActualWWUniformTree

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem wwNode_parent_eq (M k i:ℕ):i/M^(k+1)=(i/M^k)/M:=by
  rw [Nat.div_div_eq_div_mul,pow_succ]

theorem wwUniformLeafCard {M N:ℕ}{S:Finset ℕ}(hReg:wwRegularTree M N S):
    ∀ k≤N,∃a:ℕ,0<a∧∀p∈wwNodeSet M S k,(S.filter (fun i=>i/M^k=p)).card=a:=by
  intro k
  induction k with
  | zero=>
    intro hk
    refine ⟨1,by norm_num,?_⟩
    intro p hp
    rw [wwNodeSet_zero] at hp
    have he:S.filter (fun i=>i/M^0=p)={p}:=by
      ext i
      simp only [pow_zero,Nat.div_one,Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h=>h.2,fun h=>⟨h.symm ▸ hp,h⟩⟩
    rw [he,Finset.card_singleton]
  | succ k ih=>
    intro hk
    obtain ⟨a,ha,hA⟩:=ih (by omega)
    obtain ⟨b,hb,hB⟩:=hReg k (by omega)
    refine ⟨a*b,Nat.mul_pos ha hb,?_⟩
    intro p hp
    let R:=S.filter (fun i=>i/M^(k+1)=p)
    let J:=(wwNodeSet M S k).filter (fun j=>j/M=p)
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
    have hFib(j:ℕ)(hj:j∈J):(R.filter (fun i=>f i=j)).card=a:=by
      obtain ⟨hjS,hjP⟩:=Finset.mem_filter.mp hj
      have he:R.filter (fun i=>f i=j)=S.filter (fun i=>f i=j):=by
        ext i
        simp only [R,Finset.mem_filter]
        constructor
        · rintro ⟨⟨hi,_⟩,hij⟩;exact ⟨hi,hij⟩
        · rintro ⟨hi,hij⟩;exact ⟨⟨hi,by rw [wwNode_parent_eq];change f i/M=p;rw [hij];exact hjP⟩,hij⟩
      rw [he];exact hA j hjS
    change R.card=a*b
    rw [Finset.card_eq_sum_card_image f R,hIm,Finset.sum_const_nat hFib,
      show J.card=b from hB p hp,Nat.mul_comm]

end
end R532
