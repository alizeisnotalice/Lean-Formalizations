module
public import R532.ActualWWUniformFiber

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem ww_fiber_pullback_image {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (S:Finset X)(f:X→Y){U:Finset Y}(hU:U⊆S.image f):
    (S.filter (fun x=>f x∈U)).image f=U:=by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,he⟩:=Finset.mem_image.mp (hU hy)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he.symm ▸ hy⟩,he⟩

theorem ww_fiber_pullback_fiber {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (S:Finset X)(f:X→Y)(U:Finset Y){y:Y}(hy:y∈U):
    (S.filter (fun x=>f x∈U)).filter (fun x=>f x=y)=S.filter (fun x=>f x=y):=by
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hx,_⟩,h⟩;exact ⟨hx,h⟩
  · rintro ⟨hx,h⟩;exact ⟨⟨hx,h.symm ▸ hy⟩,h⟩

theorem ww_fiber_pullback_card {X Y:Type*}[DecidableEq X][DecidableEq Y]
    (S:Finset X)(f:X→Y){U:Finset Y}(hU:U⊆S.image f){b:ℕ}
    (hFib:∀y∈U,(S.filter (fun x=>f x=y)).card=b):
    (S.filter (fun x=>f x∈U)).card=U.card*b:=by
  rw [Finset.card_eq_sum_card_image f,ww_fiber_pullback_image S f hU]
  exact Finset.sum_const_nat (fun y hy=>by rw [ww_fiber_pullback_fiber S f U hy,hFib y hy])

theorem ww_composedFiber_card {X Y Z:Type*}[DecidableEq X][DecidableEq Y][DecidableEq Z]
    (S:Finset X)(f:X→Y)(g:Y→Z){b c:ℕ}
    (hF:∀y∈S.image f,(S.filter (fun x=>f x=y)).card=b)
    (hG:∀z∈(S.image f).image g,((S.image f).filter (fun y=>g y=z)).card=c):
    ∀z∈S.image (g∘f),(S.filter (fun x=>g (f x)=z)).card=b*c:=by
  intro z hz
  let R:=S.filter (fun x=>g (f x)=z)
  let U:=(S.image f).filter (fun y=>g y=z)
  have he:R.image f=U:=by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      obtain ⟨hxS,hxz⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hxS,hxz⟩
    · intro hy
      obtain ⟨hyS,hyG⟩:=Finset.mem_filter.mp hy
      obtain ⟨x,hx,hfx⟩:=Finset.mem_image.mp hyS
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hfx.symm ▸ hyG⟩,hfx⟩
  have hU:U.card=c:=hG z (by rwa [Finset.image_image])
  have hR:∀y∈U,(R.filter (fun x=>f x=y)).card=b:=by
    intro y hy
    obtain ⟨hyS,hyG⟩:=Finset.mem_filter.mp hy
    have he':R.filter (fun x=>f x=y)=S.filter (fun x=>f x=y):=by
      ext x
      simp only [R,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx,_⟩,hxy⟩;exact ⟨hx,hxy⟩
      · rintro ⟨hx,hxy⟩;exact ⟨⟨hx,hxy.symm ▸ hyG⟩,hxy⟩
    rw [he'];exact hF y hyS
  change R.card=b*c
  rw [Finset.card_eq_sum_card_image f R,he,Finset.sum_const_nat hR,hU,Nat.mul_comm]

/-- Exact two-level weighted incidence uniformization for arbitrary finite
maps, retaining all fine children of every selected intermediate fiber.
This is the combinatorial core of the coarse refinement stage, without
postulating any geometric tube containment or incidence bound. -/
theorem ww_uniform_composed_fibers {X Y Z:Type*}[DecidableEq X][DecidableEq Y][DecidableEq Z]
    (S:Finset X)(f:X→Y)(g:Y→Z)(M N:ℕ)
    (hF:∀y∈S.image f,(S.filter (fun x=>f x=y)).card≤M)
    (hG:∀z∈(S.image f).image g,((S.image f).filter (fun y=>g y=z)).card≤N):
    ∃T⊆S,∃b c:ℕ,0<b∧0<c∧
      S.card≤(2*(Nat.log 2 M+1))*(2*(Nat.log 2 N+1))*T.card∧
      (∀y∈T.image f,(T.filter (fun x=>f x=y)).card=b)∧
      (∀z∈(T.image f).image g,((T.image f).filter (fun y=>g y=z)).card=c)∧
      ∀z∈T.image (g∘f),(T.filter (fun x=>g (f x)=z)).card=b*c:=by
  obtain ⟨S₁,hS₁,b,hb,hMass,hU⟩:=ww_uniform_fiber S f M hF
  let U:=S₁.image f
  have hUsub:U⊆S.image f:=Finset.image_subset_image hS₁
  have hG':∀z∈U.image g,(U.filter (fun y=>g y=z)).card≤N:=by
    intro z hz
    have hSub:U.filter (fun y=>g y=z)⊆(S.image f).filter (fun y=>g y=z):=
      Finset.filter_subset_filter _ hUsub
    exact (Finset.card_le_card hSub).trans (hG z (Finset.image_subset_image hUsub hz))
  obtain ⟨V,hV,c,hc,hVmass,hVfib⟩:=ww_uniform_fiber U g N hG'
  let T:=S₁.filter (fun x=>f x∈V)
  have hT:T⊆S:=fun x hx=>hS₁ (Finset.mem_filter.mp hx).1
  have hIm:T.image f=V:=ww_fiber_pullback_image S₁ f hV
  have hTF:∀y∈T.image f,(T.filter (fun x=>f x=y)).card=b:=by
    intro y hy
    rw [hIm] at hy
    rw [ww_fiber_pullback_fiber S₁ f V hy]
    exact hU y (hV hy)
  have hTG:∀z∈(T.image f).image g,((T.image f).filter (fun y=>g y=z)).card=c:=by
    rw [hIm]
    exact hVfib
  refine ⟨T,hT,b,c,hb,hc,?_,hTF,hTG,ww_composedFiber_card T f g hTF hTG⟩
  have hCardS:S₁.card=U.card*b:=by
    rw [Finset.card_eq_sum_card_image f S₁]
    exact Finset.sum_const_nat hU
  have hCardT:T.card=V.card*b:=ww_fiber_pullback_card S₁ f hV (fun y hy=>hU y (hV hy))
  rw [hCardS] at hMass
  rw [hCardT]
  exact hMass.trans (by
    have H:=Nat.mul_le_mul_right b (Nat.mul_le_mul_left (2*(Nat.log 2 M+1)) hVmass)
    simpa only [Nat.mul_assoc] using H)

end
end R532
