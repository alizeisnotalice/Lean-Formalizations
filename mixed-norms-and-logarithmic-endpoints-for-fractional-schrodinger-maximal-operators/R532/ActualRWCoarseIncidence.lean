module
public import R532.ActualWWUniformComposition

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- The exact finite two-scale incidence bookkeeping (Ren–Wang
Proposition 4.3 combinatorial part). All five weighted prunings act on
actual fine incidence pairs and their images; no abstract coverage
assumption. Every retained coarse pair lifts to exactly b fine pairs,
and coarse point classes of the retained incidence family all have
exactly t coarse neighbors. The selected original point classes are
uniform with I points each, and every retained fine incidence uses
one of these points. -/
theorem rw_coarse_incidence_uniform {P Q B C:Type*}
    [DecidableEq P][DecidableEq Q][DecidableEq B][DecidableEq C]
    (R:Finset (P×Q))(cp:P→B)(cq:Q→C):
    ∃R'⊆R,∃P'⊆R.image Prod.fst,∃I b t:ℕ,0<I∧0<b∧0<t∧
      R.card≤(2*(Nat.log 2 R.card+1))^5*R'.card∧
      (∀p∈P'.image cp,(P'.filter (fun a=>cp a=p)).card=I)∧
      (∀x∈R',x.1∈P')∧
      let k:P×Q→B×C:=fun x=>(cp x.1,cq x.2)
      let W:=R'.image k
      (∀w∈W,(R'.filter (fun x=>k x=w)).card=b)∧
      (∀p∈W.image Prod.fst,(W.filter (fun w=>w.1=p)).card=t)∧
      ∀W'⊆W,(R'.filter (fun x=>k x∈W')).card=b*W'.card:=by
  let D:=2*(Nat.log 2 R.card+1)
  let f:P×Q→P×C:=fun x=>(x.1,cq x.2)
  let g:P×C→P:=Prod.fst
  let h:P×C→B×C:=fun x=>(cp x.1,x.2)
  let k:P×Q→B×C:=fun x=>(cp x.1,cq x.2)
  have hk:k=h∘f:=rfl
  have hf:∀y∈R.image f,(R.filter (fun x=>f x=y)).card≤R.card:=
    fun y _=>Finset.card_filter_le _ _
  have hg:∀p∈(R.image f).image g,((R.image f).filter (fun x=>g x=p)).card≤R.card:=
    fun p _=>(Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨R₁,hR₁,b,m,hb,hm,hLoss₁,hFiber₁,hDegree₁,hPfiber⟩:=
    ww_uniform_composed_fibers R f g R.card R.card hf hg
  let P₁:=R₁.image Prod.fst
  have hP₁:P₁⊆R.image Prod.fst:=Finset.image_subset_image hR₁
  have hP₁card:P₁.card≤R.card:=Finset.card_image_le.trans (Finset.card_le_card hR₁)
  have hCpf:∀p∈P₁.image cp,(P₁.filter (fun x=>cp x=p)).card≤R.card:=
    fun _ _=>(Finset.card_filter_le _ _).trans hP₁card
  obtain ⟨P',hP',I,hI,hLossP,hPuni⟩:=ww_uniform_fiber P₁ cp R.card hCpf
  let R₂:=R₁.filter (fun x=>x.1∈P')
  have hR₂:R₂⊆R₁:=Finset.filter_subset _ _
  have hPfiber':∀p∈P₁,(R₁.filter (fun x=>x.1=p)).card=b*m:=by
    intro p hp
    change p∈R₁.image (g∘f) at hp
    exact hPfiber p hp
  have hC₁:R₁.card=P₁.card*(b*m):=by
    rw [Finset.card_eq_sum_card_image Prod.fst R₁]
    exact Finset.sum_const_nat hPfiber'
  have hC₂:R₂.card=P'.card*(b*m):=ww_fiber_pullback_card R₁ Prod.fst hP' (fun p hp=>hPfiber' p (hP' hp))
  have hLoss₂:R.card≤D^3*R₂.card:=by
    change R.card≤D*D*R₁.card at hLoss₁
    rw [hC₁] at hLoss₁
    rw [hC₂]
    have H:=Nat.mul_le_mul_left (D*D) (Nat.mul_le_mul_right (b*m) hLossP)
    exact hLoss₁.trans (by simpa [D,pow_succ,Nat.mul_assoc] using H)
  let U₂:=R₂.image f
  have hF₂:∀y∈U₂,(R₂.filter (fun x=>f x=y)).card=b:=by
    intro y hy
    obtain ⟨x,hx,hfx⟩:=Finset.mem_image.mp hy
    have hxR:= (Finset.mem_filter.mp hx).1
    have hxP:= (Finset.mem_filter.mp hx).2
    have hy₁:y∈R₁.image f:=Finset.mem_image.mpr ⟨x,hxR,hfx⟩
    have hEq:(R₂.filter (fun x=>f x=y))=R₁.filter (fun x=>f x=y):=by
      ext r
      simp only [R₂,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hr,_⟩,hrf⟩;exact ⟨hr,hrf⟩
      · rintro ⟨hr,hrf⟩
        have he:r.1=x.1:=(show (f r).1=(f x).1 from congrArg (fun t:P×C=>t.1) (hrf.trans hfx.symm))
        exact ⟨⟨hr,he.symm ▸ hxP⟩,hrf⟩
    rw [hEq];exact hFiber₁ y hy₁
  have hC_U₂:R₂.card=U₂.card*b:=by
    rw [Finset.card_eq_sum_card_image f R₂]
    exact Finset.sum_const_nat hF₂
  have hU₂card:U₂.card≤R.card:=
    Finset.card_image_le.trans (Finset.card_le_card (hR₂.trans hR₁))
  have hh:∀w∈U₂.image h,(U₂.filter (fun x=>h x=w)).card≤R.card:=
    fun _ _=>(Finset.card_filter_le _ _).trans hU₂card
  have hh':∀p∈(U₂.image h).image Prod.fst,((U₂.image h).filter (fun x=>x.1=p)).card≤R.card:=
    fun _ _=>(Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hU₂card)
  obtain ⟨U₃,hU₃,X,t,hX,ht,hLossU,hFiberU,hWdegree,hCompositeU⟩:=
    ww_uniform_composed_fibers U₂ h Prod.fst R.card R.card hh hh'
  let R':=R₂.filter (fun x=>f x∈U₃)
  have hR':R'⊆R:=(Finset.filter_subset _ _).trans (hR₂.trans hR₁)
  have hIm:R'.image f=U₃:=ww_fiber_pullback_image R₂ f hU₃
  have hC_R':R'.card=U₃.card*b:=ww_fiber_pullback_card R₂ f hU₃ (fun y hy=>hF₂ y (hU₃ hy))
  have hLoss:R.card≤D^5*R'.card:=by
    rw [hC_U₂] at hLoss₂
    rw [hC_R']
    change U₂.card≤D*D*U₃.card at hLossU
    exact hLoss₂.trans (by
      have H:=Nat.mul_le_mul_left (D^3) (Nat.mul_le_mul_right b hLossU)
      simpa [pow_succ,Nat.mul_assoc] using H)
  have hF':∀y∈R'.image f,(R'.filter (fun x=>f x=y)).card=b:=by
    intro y hy
    rw [hIm] at hy
    rw [ww_fiber_pullback_fiber R₂ f U₃ hy]
    exact hF₂ y (hU₃ hy)
  have hG':∀w∈(R'.image f).image h,((R'.image f).filter (fun x=>h x=w)).card=X:=by
    rw [hIm]
    exact hFiberU
  have hFine:∀w∈R'.image k,(R'.filter (fun x=>k x=w)).card=b*X:=by
    rw [hk]
    exact ww_composedFiber_card R' f h hF' hG'
  have hImW:R'.image k=U₃.image h:=by rw [hk,←Finset.image_image,hIm]
  have hCoarseDegree:∀p∈(R'.image k).image Prod.fst,((R'.image k).filter (fun x=>x.1=p)).card=t:=by
    rw [hImW]
    exact hWdegree
  refine ⟨R',hR',P',hP'.trans hP₁,I,b*X,t,hI,Nat.mul_pos hb hX,ht,hLoss,hPuni,?_,?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
  · change _∧_∧_
    refine ⟨hFine,hCoarseDegree,?_⟩
    intro W' hW'
    exact (ww_fiber_pullback_card R' k hW' (fun w hw=>hFine w (hW' hw))).trans (Nat.mul_comm _ _)

end
end R532
