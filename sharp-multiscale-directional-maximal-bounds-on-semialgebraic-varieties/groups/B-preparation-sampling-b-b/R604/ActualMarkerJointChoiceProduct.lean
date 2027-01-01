module
public import R604.ActualMarkerPowerBudget

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section

/-- Simultaneous choice of the comparison formula for every fixed
number of original chains. The product of their actual finite
rosters is polynomial for fixed chain count, and all individual
choices are made before seeing a tested frequency. -/
theorem actual_marker_fixed_chain_choice_product {s K:ℕ}{ι:Fin s→Type*}
    (L:∀i,Finset (ι i))(hL:∀i,(L i).card≤K) {Freq:Type*}
    (Mono:Fin s→Freq→Prop)(Good:∀i,ι i→Freq→Prop)
    (h:∀i,∃l∈L i,∀ξ,Mono i ξ→Good i l ξ):
    ∃Q:Finset (∀i,ι i),Q.card≤K^s∧
      (∀q∈Q,∀i,q i∈L i)∧∃q∈Q,∀ξ,(∀i,Mono i ξ)→∀i,Good i (q i) ξ:=by
  let Q:Finset (∀i,ι i):=Finset.univ.image (fun q:((i:Fin s)→↥(L i))=>fun i=>(q i).val)
  refine ⟨Q,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_pi]
    simp only [Fintype.card_coe]
    calc
      _≤∏i:Fin s,K:=Finset.prod_le_prod' (fun i _=>hL i)
      _=K^s:=by simp
  · intro q hq i
    obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hq
    exact (r i).property
  · choose q hq hg using h
    let r:(i:Fin s)→↥(L i):=fun i=>⟨q i,hq i⟩
    refine ⟨q,Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,?_⟩
    intro ξ hx i
    exact hg i ξ (hx i)

end
end R604
