module
public import R604.ActualSamplingNamedGeometry
public import R604.ActualPhysicalClippedGap

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev DyadicGroupName (C S Γ Δ:Type*):=C×S×Γ×Δ

/-- Exact group-count argument in the original dyadic descent.
For each old segment the fresh clipped segment count, and no total
sample size product, bounds the number of occupied groups: each
new segment has two possible near endpoints at each level and the
fixed bounded far-recipe roster at the two levels. -/
theorem actual_dyadic_group_count {α C S Γ Δ:Type*}[DecidableEq C][DecidableEq S][DecidableEq Γ][DecidableEq Δ]
    (T:Finset α)(old:α→C)(fresh:α→S)(g₀:α→Γ)(g₁:α→Δ)
    (roster:C→Finset S)(nearL₀ nearR₀:C→Γ)(nearL₁ nearR₁:S→Δ)
    (far₀:Finset Γ)(far₁:Finset Δ)
    (hS:∀z∈T,fresh z∈roster (old z))
    (h₀:∀z∈T,g₀ z=nearL₀ (old z)∨g₀ z=nearR₀ (old z)∨g₀ z∈far₀)
    (h₁:∀z∈T,g₁ z=nearL₁ (fresh z)∨g₁ z=nearR₁ (fresh z)∨g₁ z∈far₁):
    let g:α→DyadicGroupName C S Γ Δ:=fun z=>(old z,fresh z,g₀ z,g₁ z)
    ∀c:C,((T.image g).filter (fun a=>a.1=c)).card≤
      (2+far₀.card)*(2+far₁.card)*(roster c).card:=by
  dsimp only
  intro c
  let g:α→DyadicGroupName C S Γ Δ:=fun z=>(old z,fresh z,g₀ z,g₁ z)
  let J:Finset (DyadicGroupName C S Γ Δ):=(T.image g).filter (fun a=>a.1=c)
  let A₀:Finset Γ:=insert (nearL₀ c) (insert (nearR₀ c) far₀)
  let A₁:=fun s=>insert (nearL₁ s) (insert (nearR₁ s) far₁)
  let R:S→Finset (DyadicGroupName C S Γ Δ):=fun s=>(A₀.product (A₁ s)).image (fun p:Γ×Δ=>(c,s,p.1,p.2))
  have hSub:J⊆(roster c).biUnion R:=by
    intro a ha
    obtain ⟨haT,haC⟩:=Finset.mem_filter.mp ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp haT
    change old z=c at haC
    have h0:g₀ z∈A₀:=by
      rcases h₀ z hz with h|h|h
      · exact Finset.mem_insert.mpr (Or.inl (h.trans (congrArg nearL₀ haC)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (h.trans (congrArg nearR₀ haC))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have h1:g₁ z∈A₁ (fresh z):=by
      rcases h₁ z hz with h|h|h
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    apply Finset.mem_biUnion.mpr
    refine ⟨fresh z,haC ▸ hS z hz,Finset.mem_image.mpr ⟨(g₀ z,g₁ z),Finset.mem_product.mpr ⟨h0,h1⟩,?_⟩⟩
    change (c,fresh z,g₀ z,g₁ z)=(old z,fresh z,g₀ z,g₁ z)
    rw [haC]
  have hA₀:A₀.card≤2+far₀.card:=by
    unfold A₀
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans_eq (by omega))
  have hA₁:∀s,(A₁ s).card≤2+far₁.card:=by
    intro s
    unfold A₁
    exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) 1).trans_eq (by omega))
  refine ((Finset.card_le_card hSub).trans Finset.card_biUnion_le).trans ?_
  calc
    _≤∑s∈roster c,(2+far₀.card)*(2+far₁.card):=Finset.sum_le_sum (fun s hs=>
      Finset.card_image_le.trans ((by change (A₀ ×ˢ A₁ s).card≤_;rw [Finset.card_product];exact Nat.mul_le_mul hA₀ (hA₁ s))))
    _=_:=by simp [mul_comm]

end
end R604
