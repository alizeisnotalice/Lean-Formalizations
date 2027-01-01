module
public import R604.ActualConflictObjectWitness
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section

theorem choose_four_single (n m:ℕ)(hm:0<m)(hn:0<n)(h: n≤4*m):
    n.choose m≤4*(n-1).choose (m-1):=by
  have H:=Nat.add_one_mul_choose_eq (n-1) (m-1)
  rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hm] at H
  apply Nat.le_of_mul_le_mul_right (c:=m)
  · calc
      _=n*((n-1).choose (m-1)):=H.symm
      _≤(4*m)*((n-1).choose (m-1)):=Nat.mul_le_mul_right _ h
      _=_:=by ac_rfl
  · exact hm

theorem choose_half_witness_lower (n:ℕ)(hn:16≤n)(w:ℕ)(hw:w≤4):
    n.choose (n/2)≤256*(n-w).choose (n/2-w):=by
  have H:∀j≤w,n.choose (n/2)≤4^j*(n-j).choose (n/2-j):=by
    intro j
    induction j with
    | zero=>simp
    | succ j ih =>
      intro hj
      have hj':j≤w:=by omega
      have hstep:=choose_four_single (n-j) (n/2-j) (by omega) (by omega) (by omega)
      have HH:=Nat.mul_le_mul_left (4^j) hstep
      apply (ih hj').trans
      convert HH using 1
      rw [pow_succ]
      have h1:n-j-1=n-(j+1):=by omega
      have h2:n/2-j-1=n/2-(j+1):=by omega
      rw [h1,h2,Nat.mul_assoc]
  apply (H w le_rfl).trans
  apply Nat.mul_le_mul_right
  calc _≤4^4:=Nat.pow_le_pow_right (by norm_num) hw
       _=256:=by norm_num

theorem half_supersets_count {α:Type*}[DecidableEq α] (R W:Finset α) (hW:W⊆R)
    (m:ℕ)(hm:W.card≤m):
    ((R.powersetCard m).filter (fun S=>W⊆S)).card=(R.card-W.card).choose (m-W.card):=by
  classical
  let T:Finset (Finset α):=(R\W).powersetCard (m-W.card)
  have H:((R.powersetCard m).filter (fun S=>W⊆S))=T.image (fun S=>W∪S):=by
    ext S
    constructor
    · intro h
      obtain ⟨hRm,hWS⟩:=Finset.mem_filter.mp h
      obtain ⟨hSR,hSm⟩:=Finset.mem_powersetCard.mp hRm
      apply Finset.mem_image.mpr
      refine ⟨S\W,Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
      · intro a ha
        exact Finset.mem_sdiff.mpr ⟨hSR (Finset.mem_sdiff.mp ha).1,(Finset.mem_sdiff.mp ha).2⟩
      · rw [Finset.card_sdiff_of_subset hWS,hSm]
      · ext a
        simp only [Finset.mem_union,Finset.mem_sdiff]
        exact ⟨fun ha=>by rcases ha with ha|⟨ha,_⟩;exact hWS ha;exact ha,
          fun ha=>by by_cases h:a∈W;exact Or.inl h;exact Or.inr ⟨ha,h⟩⟩
    · intro h
      obtain ⟨S',hS',rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hSsub,hScard⟩:=Finset.mem_powersetCard.mp hS'
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.subset_union_left⟩
      · exact Finset.union_subset hW (hSsub.trans Finset.sdiff_subset)
      · have hd:Disjoint W S':=Finset.disjoint_left.mpr (fun a ha hb=>(Finset.mem_sdiff.mp (hSsub hb)).2 ha)
        rw [Finset.card_union_of_disjoint hd,hScard,Nat.add_sub_of_le hm]
  rw [H,Finset.card_image_of_injOn]
  · unfold T
    rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset hW]
  · intro A hA B hB h
    have h1:(W∪A)\W=A:=by
      apply Finset.ext
      intro a
      have hs: A⊆R\W:=(Finset.mem_powersetCard.mp hA).1
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · intro H
        rcases H.1 with H1|H1
        · exact (H.2 H1).elim
        · exact H1
      · intro H
        exact ⟨Or.inr H,(Finset.mem_sdiff.mp (hs H)).2⟩
    have h2:(W∪B)\W=B:=by
      apply Finset.ext
      intro a
      have hs: B⊆R\W:=(Finset.mem_powersetCard.mp hB).1
      simp only [Finset.mem_sdiff,Finset.mem_union]
      constructor
      · intro H
        rcases H.1 with H1|H1
        · exact (H.2 H1).elim
        · exact H1
      · intro H
        exact ⟨Or.inr H,(Finset.mem_sdiff.mp (hs H)).2⟩
    -- subtracting W from both unions recovers the original subsets
    exact h1.symm.trans (congrArg (fun S:Finset α=>S\W) h) |>.trans h2

/-- Exact finite cardinal version of the at-least-4^-4 probability
for retaining at most four specified object witnesses in a uniform
half sample. -/
theorem conflict_half_retention {α:Type*}[DecidableEq α](R W:Finset α)(hR:16≤R.card)(hW:W⊆R)(hw:W.card≤4):
    (R.powersetCard (R.card/2)).card≤256*((R.powersetCard (R.card/2)).filter (fun S=>W⊆S)).card:=by
  rw [Finset.card_powersetCard,half_supersets_count R W hW _ (by omega)]
  exact choose_half_witness_lower R.card hR W.card hw

end
end R604
