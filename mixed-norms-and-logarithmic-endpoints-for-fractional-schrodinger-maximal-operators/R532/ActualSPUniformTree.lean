module
public import R532.ActualSPUniformBranches
public import R532.ActualWWUniformLeafCount
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def spRegularTree (T N:ℕ)(S:Finset ℕ):Prop:=
  ∀k<N,∃b e:ℕ,b≤T∧e≤T∧∀p∈wwNodeSet (2^T) S (k+1),
    spBranchShape T b e ((wwNodeSet (2^T) S k).filter (fun i=>i/2^T=p))

/-- All scales of the actual one-dimensional integer tree are regularized
with common cardinality, positive gap and a witnessed short pair.
No prescribed tree structure is assumed. -/
theorem spUniformTree_actual (T N:ℕ)(S:Finset ℕ):
    ∃U⊆S,spRegularTree T N U∧S.card≤ (spBranchLoss T)^N*U.card:=by
  induction N generalizing S with
  |zero=>exact ⟨S,Finset.Subset.refl S,by unfold spRegularTree;omega,by simp⟩
  |succ N ih=>
    let M:=2^T
    let f:ℕ→ℕ:=fun i=>i/M
    obtain ⟨S₁,hS₁,b,e,hb,he,hMass,hReg⟩:=spUniformBranches_actual T S
    let A:=S₁.image f
    obtain ⟨A',hA',hAreg,hAmass⟩:=ih A
    let U:=S₁.filter (fun i=>f i∈A')
    have hU:U⊆S:=fun i hi=>hS₁ (Finset.mem_filter.mp hi).1
    have hPar:U.image f=A':=wwTree_pullback_parent M S₁ hA'
    have hFib(p:ℕ)(hp:p∈A'):spBranchShape T b e (U.filter (fun i=>f i=p)):=by
      rw [wwTree_pullback_fiber M S₁ A' hp]
      exact hReg p (hA' hp)
    have hCS:S₁.card=A.card*2^b:=by
      rw [Finset.card_eq_sum_card_image f S₁]
      exact Finset.sum_const_nat (fun p hp=>(hReg p hp).2.2.1)
    have hCU:U.card=A'.card*2^b:=by
      rw [Finset.card_eq_sum_card_image f U,hPar]
      exact Finset.sum_const_nat (fun p hp=>(hFib p hp).2.2.1)
    refine ⟨U,hU,?_,?_⟩
    · unfold spRegularTree
      intro k hk
      cases k with
      |zero=>
        refine ⟨b,e,hb,he,?_⟩
        intro p hp
        rw [wwNodeSet_succ,wwNodeSet_zero] at hp
        rw [wwNodeSet_zero]
        change p∈U.image f at hp
        rw [hPar] at hp
        exact hFib p hp
      |succ k=>
        obtain ⟨b',e',hb',he',hR⟩:=hAreg k (by omega)
        refine ⟨b',e',hb',he',?_⟩
        intro p hp
        rw [wwNodeSet_succ] at hp
        change p∈wwNodeSet M (U.image f) (k+1) at hp
        rw [hPar] at hp
        rw [wwNodeSet_succ]
        change spBranchShape T b' e' ((wwNodeSet M (U.image f) k).filter (fun i=>i/M=p))
        rw [hPar]
        exact hR p hp
    · rw [hCS] at hMass
      rw [pow_succ,hCU]
      exact hMass.trans (by
        have H:=Nat.mul_le_mul_right (2^b) (Nat.mul_le_mul_left (spBranchLoss T) hAmass)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H)

theorem spUniformTree_hasWW {T N:ℕ}{U:Finset ℕ}(hU:spRegularTree T N U):
    wwRegularTree (2^T) N U:=by
  intro k hk
  obtain ⟨b,e,hb,he,hR⟩:=hU k hk
  exact ⟨2^b,by positivity,fun p hp=>(hR p hp).2.2.1⟩

theorem spUniformTree_profile {T N:ℕ}{U:Finset ℕ}(hU:spRegularTree T N U):
    ∃b e:Fin N→ℕ,∀k:Fin N,b k≤T∧e k≤T∧
      ∀p∈wwNodeSet (2^T) U (k.val+1),
        spBranchShape T (b k) (e k) ((wwNodeSet (2^T) U k.val).filter (fun i=>i/2^T=p)):=by
  choose b e hb he hR using (fun k:Fin N=>hU k.val k.isLt)
  exact ⟨b,e,fun k=>⟨hb k,he k,hR k⟩⟩

end
end R532
