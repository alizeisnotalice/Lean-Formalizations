module
public import R532.ActualRWLocalKatzTao

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwBad_row (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ)(p:ℤ×ℤ):
    rwTubeRow (rwBadIncidences R H) p=(rwTubeRow R p).filter (fun t=>t∈rwBadTubes R H):=by
  ext t
  simp only [rwTubeRow_mem_iff,rwBadIncidences,Finset.mem_filter]

theorem rwGood_row (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ)(p:ℤ×ℤ):
    rwTubeRow (rwGoodIncidences R H) p=(rwTubeRow R p).filter (fun t=>t∉rwBadTubes R H):=by
  ext t
  simp only [rwTubeRow_mem_iff,rwGoodIncidences,Finset.mem_filter]

theorem rwRow_partition (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ)(p:ℤ×ℤ):
    (rwTubeRow (rwBadIncidences R H) p).card+(rwTubeRow (rwGoodIncidences R H) p).card=
      (rwTubeRow R p).card:=by
  rw [rwBad_row,rwGood_row]
  exact Finset.card_filter_add_card_filter_not _

theorem rwBad_row_sum (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P:Finset (ℤ×ℤ))
    (hR:∀x∈R,x.1∈P)(H:ℝ):
    (rwBadIncidences R H).card=∑p∈P,(rwTubeRow (rwBadIncidences R H) p).card:=by
  have hMap:(↑(rwBadIncidences R H):Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:=
    fun x hx=>hR x (Finset.mem_filter.mp hx).1
  rw [Finset.card_eq_sum_card_fiberwise hMap]
  simp only [rwTubeRow_card]

theorem rwGood_prune {R:Finset ((ℤ×ℤ)×(ℤ×ℤ))}{P:Finset (ℤ×ℤ)}{M:ℕ}(hM:0<M)
    (hR:∀x∈R,x.1∈P)(hDegree:∀p∈P,M≤(rwTubeRow R p).card)
    {H:ℝ}(hH:0<H)(hBad:((rwBadIncidences R H).card:ℝ)≤(M:ℝ)*P.card/4):
    ∃P'⊆P,∃R'⊆R,P.card≤2*P'.card∧
      (∀x∈R',x.1∈P')∧
      (∀p∈P',(rwTubeRow R p).card≤2*(rwTubeRow R' p).card)∧
      ∀t∈R'.image Prod.snd,(rwTubeDegree R' t:ℝ)≤H:=by
  let G:=rwGoodIncidences R H
  let V:=P.filter (fun p=>2*(rwTubeRow G p).card<(rwTubeRow R p).card)
  let P':=P.filter (fun p=>¬2*(rwTubeRow G p).card<(rwTubeRow R p).card)
  let R':=G.filter (fun x=>x.1∈P')
  have hP':P'⊆P:=Finset.filter_subset _ _
  have hR':R'⊆R:=(Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hPoint:∀x∈R',x.1∈P':=fun x hx=>(Finset.mem_filter.mp hx).2
  have hV:V⊆P:=Finset.filter_subset _ _
  have Hbad(p:ℤ×ℤ)(hp:p∈V):M≤2*(rwTubeRow (rwBadIncidences R H) p).card:=by
    have he:=rwRow_partition R H p
    have hDeg:=hDegree p (hV hp)
    have hG:2*(rwTubeRow G p).card<(rwTubeRow R p).card:=(Finset.mem_filter.mp hp).2
    dsimp[G] at hG
    omega
  have hSum:V.card*M≤2*(rwBadIncidences R H).card:=by
    calc
      _=∑p∈V,M:=by simp
      _≤∑p∈V,2*(rwTubeRow (rwBadIncidences R H) p).card:=Finset.sum_le_sum Hbad
      _=2*∑p∈V,(rwTubeRow (rwBadIncidences R H) p).card:=by rw [Finset.mul_sum]
      _≤2*∑p∈P,(rwTubeRow (rwBadIncidences R H) p).card:=Nat.mul_le_mul_left _
        (Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _=>by positivity))
      _=_:=by rw [rwBad_row_sum R P hR H]
  have hSum':(V.card:ℝ)*M≤2*(rwBadIncidences R H).card:=by exact_mod_cast hSum
  have hPBound:2*V.card≤P.card:=by
    have HH:((2*V.card:ℕ):ℝ)*(M:ℝ)≤(P.card:ℝ)*M:=by
      push_cast
      nlinarith only [hSum',hBad]
    have hC:=le_of_mul_le_mul_right HH (by exact_mod_cast hM : 0<(M:ℝ))
    exact_mod_cast hC
  have hPP:V.card+P'.card=P.card:=Finset.card_filter_add_card_filter_not _
  have hP'card:P.card≤2*P'.card:=by omega
  refine ⟨P',hP',R',hR',hP'card,hPoint,?_,?_⟩
  · intro p hp
    have he:rwTubeRow R' p=rwTubeRow G p:=by
      ext t
      simp only [rwTubeRow_mem_iff,R',Finset.mem_filter,hp,and_true]
    rw [he]
    exact le_of_not_gt (Finset.mem_filter.mp hp).2
  · intro t ht
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
    have hG:x∈G:=(Finset.mem_filter.mp hx).1
    have hNot:x.2∉rwBadTubes R H:=(Finset.mem_filter.mp hG).2
    have hxT:x.2∈R.image Prod.snd:=Finset.mem_image_of_mem _ (hR' hx)
    have hBound:(rwTubeDegree R x.2:ℝ)≤H:=le_of_not_gt (fun h=>hNot (Finset.mem_filter.mpr ⟨hxT,h⟩))
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun y=>y.2=x.2) hR') : (rwTubeDegree R' x.2:ℝ)≤rwTubeDegree R x.2).trans hBound

end
end R532
