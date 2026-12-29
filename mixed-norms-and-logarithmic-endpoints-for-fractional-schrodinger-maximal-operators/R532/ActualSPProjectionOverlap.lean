module
public import R532.ActualSPProjectionCollision
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Strict-coordinate antichain in an integer rectangle:
one diagonal difference per pair, hence linear overlap cardinal. -/
theorem spPair_antichain_card (P:Finset (ℕ × ℕ))(a b L R:ℕ)
    (hBox:P⊆Finset.Ico a (a+L) ×ˢ Finset.Ico b (b+R))
    (hAnti:∀p∈P,∀q∈P,p.1<q.1→ p.2<q.2→ False):
    P.card≤ L+R+1:=by
  let f(p:ℕ × ℕ):ℤ:=(p.1:ℤ)-(p.2:ℤ)
  have hInj:(P:Set (ℕ × ℕ)).InjOn f:=by
    intro p hp q hq he
    change (p.1:ℤ)-(p.2:ℤ)=(q.1:ℤ)-(q.2:ℤ) at he
    have h1:p.1=q.1:=by
      by_contra! hn
      rcases lt_or_gt_of_ne hn with h|h
      · exact hAnti p hp q hq h (by omega)
      · exact hAnti q hq p hp h (by omega)
    exact Prod.ext h1 (by omega)
  let V:=Finset.Icc ((a:ℤ)-b-R) ((a:ℤ)-b+L)
  have hSub:P.image f⊆V:=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp (hBox hp)
    obtain ⟨h11,h12⟩:=Finset.mem_Ico.mp h1
    obtain ⟨h21,h22⟩:=Finset.mem_Ico.mp h2
    exact Finset.mem_Icc.mpr ⟨by dsimp[f];omega,by dsimp[f];omega⟩
  have hC:V.card=L+R+1:=by dsimp[V];rw [Int.card_Icc];omega
  rw [←Finset.card_image_of_injOn hInj,←hC]
  exact Finset.card_le_card hSub

def spProjectionActive (c:ℝ)(A B:ℕ→Finset ℕ)(I J:Finset ℕ)(z:ℤ):Finset (ℕ × ℕ):=
  (I ×ˢ J).filter (fun p=>z∈spProjectedCells c (A p.1) (B p.2))

/-- Ordered and separated child families force the actual projection
cell incidences to form a strict-coordinate antichain. -/
theorem spProjectionActive_anti {c:ℝ}(hc:0≤c)
    (A B:ℕ→Finset ℕ)(I J:Finset ℕ)(z:ℤ)
    (hA:∀i∈I,∀j∈I,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ))
    (hB:∀i∈J,∀j∈J,i<j→∀x∈B i,∀y∈B j,x≤ y):
    ∀p∈spProjectionActive c A B I J z,∀q∈spProjectionActive c A B I J z,
      p.1<q.1→ p.2<q.2→ False:=by
  intro p hp q hq hp1 hp2
  obtain ⟨hpIJ,hpZ⟩:=Finset.mem_filter.mp hp
  obtain ⟨hqIJ,hqZ⟩:=Finset.mem_filter.mp hq
  obtain ⟨hpI,hpJ⟩:=Finset.mem_product.mp hpIJ
  obtain ⟨hqI,hqJ⟩:=Finset.mem_product.mp hqIJ
  obtain ⟨x,hx,y,hy,he⟩:=spProjectedCells_witness hpZ
  obtain ⟨x',hx',y',hy',he'⟩:=spProjectedCells_witness hqZ
  have hD:=spSameFloor_dist (he'.trans he.symm)
  have hA1:=hA p.1 hpI q.1 hqI hp1 x hx x' hx'
  have hB1:(y:ℝ)≤(y':ℝ):=by exact_mod_cast hB p.2 hpJ q.2 hqJ hp2 y hy y' hy'
  have hB2:=mul_le_mul_of_nonneg_left hB1 hc
  linarith only [(abs_le.mp hD).2,hA1,hB2]

theorem spProjectionActive_card {c:ℝ}(hc:0≤c)
    (A B:ℕ→Finset ℕ)(a b L R:ℕ)(z:ℤ)
    (hA:∀i∈Finset.Ico a (a+L),∀j∈Finset.Ico a (a+L),i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ))
    (hB:∀i∈Finset.Ico b (b+R),∀j∈Finset.Ico b (b+R),i<j→∀x∈B i,∀y∈B j,x≤ y):
    (spProjectionActive c A B (Finset.Ico a (a+L)) (Finset.Ico b (b+R)) z).card≤ L+R+1:=by
  exact spPair_antichain_card _ a b L R (Finset.filter_subset _ _) (spProjectionActive_anti hc A B _ _ z hA hB)

theorem spProjectionCenters_order {D G:ℝ}(hD:0≤ D)(hG:4*D+1<G)
    (A:ℕ→Finset ℕ)(a:ℕ→ℝ)(I:Finset ℕ)
    (hCenters:∀i∈I,∀j∈I,i<j→a i+G≤ a j)
    (hWithin:∀i∈I,∀x∈A i,|(x:ℝ)-a i|≤ D):
    ∀i∈I,∀j∈I,i<j→∀x∈A i,∀y∈A j,(x:ℝ)+1<(y:ℝ):=by
  intro i hi j hj hij x hx y hy
  have H:=hCenters i hi j hj hij
  have hX:=abs_le.mp (hWithin i hi x hx)
  have hY:=abs_le.mp (hWithin j hj y hy)
  linarith only [H,hX.1,hX.2,hY.1,hY.2,hG,hD]

end
end R532
