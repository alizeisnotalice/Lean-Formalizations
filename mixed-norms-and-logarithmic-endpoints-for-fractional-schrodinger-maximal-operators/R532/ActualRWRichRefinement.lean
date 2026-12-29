module
public import R532.ActualRWNiceGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwTubePointCount (P:Finset (ℤ×ℤ))(δ:ℝ)(t:ℤ×ℤ):ℕ:=
  (P.filter (fun p=>rwClosedSixIncidence δ δ p t)).card

theorem rwClosedFineIncidences_flip (P T:Finset (ℤ×ℤ))(δ:ℝ):
    rwClosedFineIncidences P T (fun _=>1) δ=∑t∈T,(rwTubePointCount P δ t:ℝ):=by
  unfold rwClosedFineIncidences rwClosedFineCount rwTubePointCount
  simp only [one_mul]
  simp_rw [Finset.card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,Finset.sum_filter]
  rw [Finset.sum_comm]

theorem rwRestricted_incidence_card {δ:ℝ}(hδ:0<δ)
    (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P T:Finset (ℤ×ℤ))
    (hR:∀x∈R,x.1∈P∧x.2∈T∧rwIncident δ x.1 x.2):
    (R.card:ℝ)≤rwClosedFineIncidences P T (fun _=>1) δ:=by
  let W:Finset ((ℤ×ℤ)×(ℤ×ℤ)):=(P×ˢT).filter (fun x=>rwClosedSixIncidence δ δ x.1 x.2)
  have hSub:R⊆W:=by
    intro x hx
    obtain ⟨hp,ht,hi⟩:=hR x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,ht⟩,
      rwSixIncidence_closed (rwIncident_six hδ hi)⟩
  have hCard:W.card=∑p∈P,rwClosedFineCount T δ p:=by
    have hMap:(↑W:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo Prod.fst P:=
      fun x hx=>(Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    apply Finset.sum_congr rfl
    intro p hp
    let V:=T.filter (rwClosedSixIncidence δ δ p)
    have he:W.filter (fun x=>x.1=p)=V.image (fun t=>(p,t)):=by
      ext x
      simp only [W,V,Finset.mem_filter,Finset.mem_product,Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨_,ht⟩,hi⟩,he⟩
        exact ⟨x.2,⟨ht,he ▸ hi⟩,Prod.ext he.symm rfl⟩
      · rintro ⟨t,⟨ht,hi⟩,rfl⟩
        exact ⟨⟨⟨hp,ht⟩,hi⟩,rfl⟩
    rw [he,Finset.card_image_of_injective _ (fun i j h=>congrArg Prod.snd h)]
    rfl
  have H:(R.card:ℝ)≤(W.card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
  rw [hCard,Nat.cast_sum] at H
  simpa only [rwClosedFineIncidences,one_mul] using H

/-- A true weighted richness pigeonhole: prune actual restricted fine
incidences by the dyadic richness of their original tube, measured
against the entire specified physical point set. Every retained tube
has unrestricted richness in [r,2r), and at least a reciprocal-log
fraction of the original restricted incidences survives. -/
theorem rw_rich_refinement {δ:ℝ}(hδ:0<δ)
    (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR:R.Nonempty)(P:Finset (ℤ×ℤ))
    (hInc:∀x∈R,x.1∈P∧rwIncident δ x.1 x.2):
    ∃R'⊆R,∃r:ℕ,0<r∧R'.Nonempty∧
      R.card≤(Nat.log 2 P.card+1)*R'.card∧
      ∀t∈R'.image Prod.snd,r≤rwTubePointCount P δ t∧rwTubePointCount P δ t<2*r:=by
  let K:=Nat.log 2 P.card+1
  let f:((ℤ×ℤ)×(ℤ×ℤ))→ℕ:=fun x=>Nat.log 2 (rwTubePointCount P δ x.2)
  have hf:∀x∈R,f x∈Finset.range K:=fun x _=>Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_filter_le _ _)))
  let W(k:ℕ):=R.filter (fun x=>f x=k)
  have hSum:R.card=∑k∈Finset.range K,(W k).card:=
    Finset.card_eq_sum_card_fiberwise hf
  obtain ⟨k,hk,hMass⟩:=ww_weighted_pigeonhole (Finset.range K)
    (Finset.nonempty_range_iff.mpr (by dsimp[K];omega)) (fun k=>(W k).card)
  let R':=W k
  let r:=2^k
  have hr:0<r:=by dsimp[r];positivity
  have hLoss:R.card≤K*R'.card:=by rw [←hSum,Finset.card_range] at hMass;exact hMass
  have hne:0<R'.card:=by
    by_contra h
    push_neg at h
    have h0:R'.card=0:=Nat.eq_zero_of_le_zero h
    rw [h0,mul_zero] at hLoss
    exact (Nat.not_le_of_lt (Finset.card_pos.mpr hR)) hLoss
  refine ⟨R',Finset.filter_subset _ _,r,hr,Finset.card_pos.mp hne,hLoss,?_⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
  obtain ⟨hxR,hfx⟩:=Finset.mem_filter.mp hx
  have hN:0<rwTubePointCount P δ x.2:=Finset.card_pos.mpr
    ⟨x.1,Finset.mem_filter.mpr ⟨(hInc x hxR).1,rwSixIncidence_closed
      (rwIncident_six hδ (hInc x hxR).2)⟩⟩
  have hL:=Nat.pow_log_le_self 2 hN.ne'
  have hU:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (rwTubePointCount P δ x.2)
  change Nat.log 2 (rwTubePointCount P δ x.2)=k at hfx
  rw [hfx] at hL hU
  exact ⟨hL,by simpa [r,pow_succ,Nat.mul_comm] using hU⟩

theorem rwRich_fine_lower (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(P:Finset (ℤ×ℤ))(δ:ℝ)(r:ℕ)
    (hr:∀t∈R.image Prod.snd,r≤rwTubePointCount P δ t):
    (r:ℝ)*(R.image Prod.snd).card≤rwClosedFineIncidences P (R.image Prod.snd) (fun _=>1) δ:=by
  rw [rwClosedFineIncidences_flip]
  calc
    _=∑t∈R.image Prod.snd,(r:ℝ):=by simp [nsmul_eq_mul,mul_comm]
    _≤_:=Finset.sum_le_sum (fun t ht=>by exact_mod_cast hr t ht)

end
end R532
