module
public import R604.ActualDyadicGroupCount
public import R604.ActualPhysicalClippedGap

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

theorem actual_augmented_dyadic_group_count {α C S Γ Δ:Type*}[DecidableEq C][DecidableEq S][DecidableEq Γ][DecidableEq Δ]
    (T:Finset α)(old:α→C)(fresh:α→S)(g₀:α→Γ)(g₁:α→Δ)
    (roster:C→Finset S)(A₀:C→Finset Γ)(A₁:S→Finset Δ)(K₀ K₁:ℕ)
    (hA₀:∀c,(A₀ c).card≤K₀)(hA₁:∀s,(A₁ s).card≤K₁)
    (hS:∀z∈T,fresh z∈roster (old z))
    (h₀:∀z∈T,g₀ z∈A₀ (old z))
    (h₁:∀z∈T,g₁ z∈A₁ (fresh z)):
    let g:α→DyadicGroupName C S Γ Δ:=fun z=>(old z,fresh z,g₀ z,g₁ z)
    ∀c:C,((T.image g).filter (fun a=>a.1=c)).card≤
      K₀*K₁*(roster c).card:=by
  dsimp only
  intro c
  let g:α→DyadicGroupName C S Γ Δ:=fun z=>(old z,fresh z,g₀ z,g₁ z)
  let J:Finset (DyadicGroupName C S Γ Δ):=(T.image g).filter (fun a=>a.1=c)
  let R:S→Finset (DyadicGroupName C S Γ Δ):=fun s=>((A₀ c).product (A₁ s)).image (fun p:Γ×Δ=>(c,s,p.1,p.2))
  have hSub:J⊆(roster c).biUnion R:=by
    intro a ha
    obtain ⟨haT,haC⟩:=Finset.mem_filter.mp ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp haT
    change old z=c at haC
    have h0:g₀ z∈A₀ c:=by
      rw [←haC];exact h₀ z hz
    have h1:g₁ z∈A₁ (fresh z):=h₁ z hz
    apply Finset.mem_biUnion.mpr
    refine ⟨fresh z,haC ▸ hS z hz,Finset.mem_image.mpr ⟨(g₀ z,g₁ z),Finset.mem_product.mpr ⟨h0,h1⟩,?_⟩⟩
    change (c,fresh z,g₀ z,g₁ z)=(old z,fresh z,g₀ z,g₁ z)
    rw [haC]
  refine ((Finset.card_le_card hSub).trans Finset.card_biUnion_le).trans ?_
  calc
    _≤∑s∈roster c,K₀*K₁:=Finset.sum_le_sum (fun s hs=>
      Finset.card_image_le.trans ((by change (A₀ c ×ˢ A₁ s).card≤_;rw [Finset.card_product];exact Nat.mul_le_mul (hA₀ c) (hA₁ s))))
    _=_:=by simp [mul_comm]

end
end R604
