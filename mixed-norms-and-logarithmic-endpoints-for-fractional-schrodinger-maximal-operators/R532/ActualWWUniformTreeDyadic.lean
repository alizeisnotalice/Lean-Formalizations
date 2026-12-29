module
public import R532.ActualWWUniformTree
public import R532.ActualWWUniformFiberDyadic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwRegularDyadicTree (M N:ℕ)(S:Finset ℕ):Prop:=
  ∀k<N,∃b:ℕ,b≤Nat.log 2 M∧∀p∈wwNodeSet M S (k+1),
    ((wwNodeSet M S k).filter (fun i=>i/M=p)).card=2^b

theorem ww_uniform_tree_dyadic {M:ℕ}(hM:0<M)(N:ℕ)(S:Finset ℕ):
    ∃T⊆S,wwRegularDyadicTree M N T ∧
      S.card≤(2*(Nat.log 2 M+1))^N*T.card:=by
  induction N generalizing S with
  | zero=>exact ⟨S,Finset.Subset.refl S,by unfold wwRegularDyadicTree;omega,by simp⟩
  | succ N ih=>
    let f:ℕ→ℕ:=fun i=>i/M
    obtain ⟨S₁,hS₁,j,hj,hMass,hReg⟩:=ww_uniform_fiber_dyadic S f M
      (fun p hp=>wwTree_parent_degree M hM S p)
    let b:=2^j
    let U:=S₁.image f
    obtain ⟨U',hU',hUreg,hUmass⟩:=ih U
    let T:=S₁.filter (fun i=>f i∈U')
    have hT:T⊆S:=fun i hi=>hS₁ (Finset.mem_filter.mp hi).1
    have hPar:T.image f=U':=wwTree_pullback_parent M S₁ hU'
    have hFib(p:ℕ)(hp:p∈U'): (T.filter (fun i=>f i=p)).card=b:=by
      rw [wwTree_pullback_fiber M S₁ U' hp]
      exact hReg p (hU' hp)
    have hCS:S₁.card=U.card*b:=by
      rw [Finset.card_eq_sum_card_image f S₁]
      exact Finset.sum_const_nat hReg
    have hCT:T.card=U'.card*b:=by
      rw [Finset.card_eq_sum_card_image f T,hPar]
      exact Finset.sum_const_nat hFib
    refine ⟨T,hT,?_,?_⟩
    · unfold wwRegularDyadicTree
      intro k hk
      cases k with
      | zero=>
        refine ⟨j,hj,?_⟩
        intro p hp
        rw [wwNodeSet_succ,wwNodeSet_zero] at hp
        rw [wwNodeSet_zero]
        change p∈T.image f at hp
        rw [hPar] at hp
        exact hFib p hp
      | succ k=>
        have hK:k<N:=by omega
        obtain ⟨b',hb',hR⟩:=hUreg k hK
        refine ⟨b',hb',?_⟩
        intro p hp
        rw [wwNodeSet_succ] at hp
        rw [hPar] at hp
        rw [wwNodeSet_succ M T k]
        change ((wwNodeSet M (T.image f) k).filter (fun i=>i/M=p)).card=2^b'
        rw [hPar]
        exact hR p hp
    · rw [hCS] at hMass
      rw [pow_succ,hCT]
      exact hMass.trans (by
        have H:=Nat.mul_le_mul_right b (Nat.mul_le_mul_left (2*(Nat.log 2 M+1)) hUmass)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H)


end
end R532
