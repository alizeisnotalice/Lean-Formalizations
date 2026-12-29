module
public import R532.ActualRWPairEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubeDegree (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(t:ℤ×ℤ):ℕ:=
  (R.filter (fun x=>x.2=t)).card

theorem rwTubeRow_mem_iff (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(p t:ℤ×ℤ):
    t∈rwTubeRow R p↔(p,t)∈R:=by
  constructor
  · intro ht
    obtain ⟨x,hx,hxt⟩:=Finset.mem_image.mp ht
    obtain ⟨hxR,hxp⟩:=Finset.mem_filter.mp hx
    have he:x=(p,t):=Prod.ext hxp hxt
    exact he ▸ hxR
  · intro h
    exact Finset.mem_image.mpr ⟨(p,t),Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem rwTubeDegree_sum (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P:Finset (ℤ×ℤ))
    (hR:∀x∈R,x.1∈P)(t:ℤ×ℤ):
    (rwTubeDegree R t:ℝ)=∑p∈P,if t∈rwTubeRow R p then (1:ℝ) else 0:=by
  let V:=P.filter (fun p=>t∈rwTubeRow R p)
  have he:R.filter (fun x=>x.2=t)=V.image (fun p=>(p,t)):=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR,hxt⟩:=Finset.mem_filter.mp hx
      have hxP:=hR x hxR
      have he:x=(x.1,t):=Prod.ext rfl hxt
      exact Finset.mem_image.mpr ⟨x.1,Finset.mem_filter.mpr ⟨hxP,(rwTubeRow_mem_iff _ _ _).2 (he ▸ hxR)⟩,he.symm⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨(rwTubeRow_mem_iff _ _ _).1 (Finset.mem_filter.mp hp).2,rfl⟩
  unfold rwTubeDegree
  rw [he,Finset.card_image_of_injective _ (fun x y h=>congrArg Prod.fst h),←Finset.sum_filter]
  simp [V]

theorem rwCommonRow_sum (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(T:Finset (ℤ×ℤ))
    (hT:R.image Prod.snd⊆T)(p q:ℤ×ℤ):
    (((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ)=
      ∑t∈T,(if t∈rwTubeRow R p then (1:ℝ) else 0)*(if t∈rwTubeRow R q then (1:ℝ) else 0):=by
  have he:rwTubeRow R p∩rwTubeRow R q=T.filter (fun t=>t∈rwTubeRow R p∧t∈rwTubeRow R q):=by
    ext t
    simp only [Finset.mem_inter,Finset.mem_filter]
    exact ⟨fun h=>⟨hT (rwTubeRow_subset R p h.1),h⟩,fun h=>h.2⟩
  rw [he,Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Nat.cast_one,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hp:t∈rwTubeRow R p <;> by_cases hq:t∈rwTubeRow R q <;> simp [hp,hq]

theorem rwTupleEnergy_eq (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P:Finset (ℤ×ℤ))
    (hR:∀x∈R,x.1∈P):
    (∑p∈P,∑q∈P,(((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ))=
      ∑t∈R.image Prod.snd,(rwTubeDegree R t:ℝ)^2:=by
  let T:=R.image Prod.snd
  let a:ℤ×ℤ→ℤ×ℤ→ℝ:=fun p t=>if t∈rwTubeRow R p then 1 else 0
  have he(p q:ℤ×ℤ):(((rwTubeRow R p)∩(rwTubeRow R q)).card:ℝ)=∑t∈T,a p t*a q t:=
    rwCommonRow_sum R T (fun _ h=>h) p q
  simp_rw [he]
  calc
    _=∑p∈P,∑t∈T,∑q∈P,a p t*a q t:=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑t∈T,∑p∈P,∑q∈P,a p t*a q t:=Finset.sum_comm
    _=∑t∈T,(∑p∈P,a p t)^2:=by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [←Finset.mul_sum,←Finset.sum_mul,sq]
    _=_:=by
      apply Finset.sum_congr rfl
      intro t ht
      rw [rwTubeDegree_sum R P hR t]

def rwBadTubes (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ):Finset (ℤ×ℤ):=
  (R.image Prod.snd).filter (fun t=>H<(rwTubeDegree R t:ℝ))

def rwBadIncidences (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  R.filter (fun x=>x.2∈rwBadTubes R H)

def rwGoodIncidences (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(H:ℝ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  R.filter (fun x=>x.2∉rwBadTubes R H)

theorem rwBadIncidences_card (R:Finset ((ℤ×ℤ)×(ℤ×ℤ))){H:ℝ}(hH:0<H):
    ((rwBadIncidences R H).card:ℝ)≤(1/H)*∑t∈R.image Prod.snd,(rwTubeDegree R t:ℝ)^2:=by
  let T:=rwBadTubes R H
  let Rb:=rwBadIncidences R H
  have hMap:(↑Rb:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.snd T:=fun x hx=>(Finset.mem_filter.mp hx).2
  change (Rb.card:ℝ)≤_
  rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum,Finset.mul_sum]
  have hF(t:ℤ×ℤ)(ht:t∈T):Rb.filter (fun x=>x.2=t)=R.filter (fun x=>x.2=t):=by
    ext x
    simp only [Rb,rwBadIncidences,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ ht⟩,h.2⟩⟩
  calc
    _≤∑t∈T,(1/H)*(rwTubeDegree R t:ℝ)^2:=by
      apply Finset.sum_le_sum
      intro t ht
      rw [hF t ht]
      change (rwTubeDegree R t:ℝ)≤_
      rw [one_div,←div_eq_inv_mul]
      apply (le_div_iff₀ hH).2
      have Ht:H<(rwTubeDegree R t:ℝ):=(Finset.mem_filter.mp ht).2
      rw [sq]
      exact mul_le_mul_of_nonneg_left Ht.le (Nat.cast_nonneg _)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)

end
end R532
