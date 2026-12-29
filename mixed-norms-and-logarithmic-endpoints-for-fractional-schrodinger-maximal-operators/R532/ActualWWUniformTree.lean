module
public import R532.ActualWWUniformFiber

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def wwNodeSet (M:ℕ)(S:Finset ℕ)(k:ℕ):Finset ℕ:=S.image (fun i=>i/M^k)

def wwRegularTree (M N:ℕ)(S:Finset ℕ):Prop:=
  ∀k<N,∃b:ℕ,0<b∧∀p∈wwNodeSet M S (k+1),
    ((wwNodeSet M S k).filter (fun i=>i/M=p)).card=b

theorem wwNodeSet_zero (M:ℕ)(S:Finset ℕ):wwNodeSet M S 0=S:=by
  simp [wwNodeSet]

theorem wwNodeSet_succ (M:ℕ)(S:Finset ℕ)(k:ℕ):
    wwNodeSet M S (k+1)=wwNodeSet M (S.image (fun i=>i/M)) k:=by
  unfold wwNodeSet
  rw [Finset.image_image]
  congr 1
  funext i
  change i/M^(k+1)=(i/M)/M^k
  rw [Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm]

theorem wwTree_parent_degree (M:ℕ)(hM:0<M)(S:Finset ℕ)(p:ℕ):
    (S.filter (fun i=>i/M=p)).card≤M:=by
  have hSub:S.filter (fun i=>i/M=p)⊆Finset.Ico (p*M) ((p+1)*M):=by
    intro i hi
    have he: i/M=p:=(Finset.mem_filter.mp hi).2
    exact Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hM).1 he.ge,
      (Nat.div_lt_iff_lt_mul hM).1 (by omega)⟩
  exact (Finset.card_le_card hSub).trans_eq (by rw [Nat.card_Ico,Nat.add_mul,one_mul];omega)

theorem wwTree_pullback_parent (M:ℕ)(S:Finset ℕ){U:Finset ℕ}(hU:U⊆S.image (fun i=>i/M)):
    ((S.filter (fun i=>i/M∈U)).image (fun i=>i/M))=U:=by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hi).2
  · intro hp
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp (hU hp)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm ▸ hp⟩,he⟩

theorem wwTree_pullback_fiber (M:ℕ)(S:Finset ℕ)(U:Finset ℕ){p:ℕ}(hp:p∈U):
    (S.filter (fun i=>i/M∈U)).filter (fun i=>i/M=p)=S.filter (fun i=>i/M=p):=by
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hi,_⟩,h⟩;exact ⟨hi,h⟩
  · rintro ⟨hi,h⟩;exact ⟨⟨hi,h.symm ▸ hp⟩,h⟩

/-- Uniform actual branching at every level of a finite nested tree,
obtained by bottom-up trimming actual children in a dyadic cardinal class.
Each step loses at most 2(log₂ M+1); no uniformity premise. -/
theorem ww_uniform_tree {M:ℕ}(hM:0<M)(N:ℕ)(S:Finset ℕ):
    ∃T⊆S,wwRegularTree M N T ∧
      S.card≤(2*(Nat.log 2 M+1))^N*T.card:=by
  induction N generalizing S with
  | zero=>exact ⟨S,Finset.Subset.refl S,by unfold wwRegularTree;omega,by simp⟩
  | succ N ih=>
    let f:ℕ→ℕ:=fun i=>i/M
    obtain ⟨S₁,hS₁,b,hb,hMass,hReg⟩:=ww_uniform_fiber S f M
      (fun p hp=>wwTree_parent_degree M hM S p)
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
    · unfold wwRegularTree
      intro k hk
      cases k with
      | zero=>
        refine ⟨b,hb,?_⟩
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
        change ((wwNodeSet M (T.image f) k).filter (fun i=>i/M=p)).card=b'
        rw [hPar]
        exact hR p hp
    · rw [hCS] at hMass
      rw [pow_succ,hCT]
      exact hMass.trans (by
        have H:=Nat.mul_le_mul_right b (Nat.mul_le_mul_left (2*(Nat.log 2 M+1)) hUmass)
        simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using H)

end
end R532
