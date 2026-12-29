module
public import R532.ActualABCBalancedAtStep
@[expose] public section
namespace R532
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1200000
variable {G:Type*}[AddCommGroup G]

def abcShiftCell (A U:Finset G)(a:G):Finset G:=A∩(U+{a})

theorem abcShiftCell_le (A U:Finset G)(a:G):
    (abcShiftCell A U a).card≤U.card:=by
  have h:(abcShiftCell A U a)⊆U+{a}:=Finset.inter_subset_right
  exact (Finset.card_le_card h).trans (by simp)

theorem abcShiftCell_eq (A U:Finset G)(a:G):
    (abcShiftCell A U a).card=(U.filter (fun u=>a+u∈A)).card:=by
  have h:abcShiftCell A U a=(U.filter (fun u=>a+u∈A)).image (fun u=>a+u):=by
    ext z
    simp only [abcShiftCell,Finset.mem_inter,Finset.mem_add,Finset.mem_singleton,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨hz,u,hu,v,rfl,he⟩
      exact ⟨u,⟨hu,by rwa[add_comm,he]⟩,by rw[add_comm,he]⟩
    · rintro ⟨u,⟨hu,hua⟩,rfl⟩
      exact ⟨hua,u,hu,a,rfl,add_comm u a⟩
  rw[h,Finset.card_image_of_injective]
  exact fun u v h=>add_left_cancel h

theorem abc_popular_shifts (A U:Finset G)(hA:A.Nonempty)(hU:U.Nonempty){τ:ℝ}
    (hτ:0<τ)(hSym:U⊆abcSym A τ):
    ∃P⊆A,τ*(A.card:ℝ)/2≤P.card ∧
      ∀a∈P,τ*(U.card:ℝ)/2≤(abcShiftCell A U a).card:=by
  let P:=A.filter (fun a=>τ*(U.card:ℝ)/2≤(abcShiftCell A U a).card)
  have hupos:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  have hsum:τ*(A.card:ℝ)*U.card≤∑a∈A,((abcShiftCell A U a).card:ℝ):=by
    simp_rw[abcShiftCell_eq,bsgCard_filter_real]
    rw[Finset.sum_comm]
    have H:∀u∈U,τ*(A.card:ℝ)≤∑a∈A,if a+u∈A then (1:ℝ) else 0:=by
      intro u hu
      rw[←bsgCard_filter_real]
      exact (Finset.mem_filter.mp (hSym hu)).2
    have HH:=Finset.sum_le_sum H
    simp only[Finset.sum_const,nsmul_eq_mul] at HH
    nlinarith only[HH]
  have hUpper:∑a∈A,((abcShiftCell A U a).card:ℝ)≤(P.card:ℝ)*U.card+(A.card:ℝ)*(τ*(U.card:ℝ)/2):=by
    rw[←Finset.sum_filter_add_sum_filter_not A (fun a=>τ*(U.card:ℝ)/2≤(abcShiftCell A U a).card)]
    apply add_le_add
    · calc
        _≤∑a∈P,(U.card:ℝ):=Finset.sum_le_sum (fun a ha=>by exact_mod_cast abcShiftCell_le A U a)
        _=_:=by simp[nsmul_eq_mul,P]
    · calc
        _≤∑a∈A.filter (fun a=>¬τ*(U.card:ℝ)/2≤(abcShiftCell A U a).card),τ*(U.card:ℝ)/2:=
          Finset.sum_le_sum (fun a ha=>le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ha).2))
        _≤∑a∈A,τ*(U.card:ℝ)/2:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha hnot=>show 0≤τ*(U.card:ℝ)/2 from by positivity)
        _=_:=by simp[nsmul_eq_mul]
  refine ⟨P,Finset.filter_subset _ _,?_,fun a ha=>(Finset.mem_filter.mp ha).2⟩
  apply le_of_mul_le_mul_right _ hupos
  nlinarith only[hsum,hUpper]

/-- Genuine finite packing of the popular translates inside A. The
intersections, rather than the full translates, are disjoint. -/
theorem abc_popular_packing (A U P:Finset G)(hP:P⊆A){τ:ℝ}
    (hτ:0<τ)(hU:U.Nonempty)
    (hPop:∀a∈P,τ*(U.card:ℝ)/2≤(abcShiftCell A U a).card):
    ∃T⊆P, (T.card:ℝ)*(τ*(U.card:ℝ)/2)≤A.card ∧ P⊆T+(U-U):=by
  let Q(T:Finset G):Prop:=∀a∈T,∀b∈T,a≠b→Disjoint (abcShiftCell A U a) (abcShiftCell A U b)
  let S:=P.powerset.filter Q
  have h0:(∅:Finset G)∈S:=by simp[S,Q]
  obtain ⟨T,hT,hMax⟩:=Finset.exists_max_image S Finset.card ⟨∅,h0⟩
  have hTP:T⊆P:=Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hD:= (Finset.mem_filter.mp hT).2
  refine ⟨T,hTP,?_,?_⟩
  · have hUcard:=Finset.card_biUnion (s:=T) (t:=abcShiftCell A U) (fun a ha b hb he=>hD a ha b hb he)
    have hS:T.biUnion (abcShiftCell A U)⊆A:=by
      intro z hz
      obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
      exact (Finset.mem_inter.mp hz).1
    calc
      _=∑a∈T,τ*(U.card:ℝ)/2:=by simp[nsmul_eq_mul]
      _≤∑a∈T,((abcShiftCell A U a).card:ℝ):=Finset.sum_le_sum (fun a ha=>hPop a (hTP ha))
      _=((T.biUnion (abcShiftCell A U)).card:ℝ):=by rw[hUcard,Nat.cast_sum]
      _≤_:=by exact_mod_cast Finset.card_le_card hS
  intro a ha
  have hEx:∃x∈T,¬Disjoint (abcShiftCell A U a) (abcShiftCell A U x):=by
    by_contra hn
    push_neg at hn
    have haT:a∉T:=by
      intro h
      have H:=hn a h
      have hu:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
      have hp:0<((abcShiftCell A U a).card:ℝ):=(show 0<τ*(U.card:ℝ)/2 by positivity).trans_le (hPop a ha)
      have he:abcShiftCell A U a=∅:=by
        by_contra hne
        obtain ⟨z,hz⟩:=Finset.nonempty_iff_ne_empty.mpr hne
        exact Finset.disjoint_left.mp H hz hz
      simp [he] at hp
    have hi:insert a T∈S:=by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset ha hTP),?_⟩
      intro b hb c hc hne
      rcases Finset.mem_insert.mp hb with rfl|hb'
      · rcases Finset.mem_insert.mp hc with he|hc'
        · exact False.elim (hne he.symm)
        · exact hn c hc'
      · rcases Finset.mem_insert.mp hc with rfl|hc'
        · exact (hn b hb').symm
        · exact hD b hb' c hc' hne
    have H:=hMax (insert a T) hi
    rw[Finset.card_insert_of_notMem haT] at H
    omega
  obtain ⟨x,hx,hnd⟩:=hEx
  obtain ⟨z,hza,hzx⟩:=Finset.not_disjoint_iff.mp hnd
  obtain ⟨u,hu,v,hv,he⟩:=Finset.mem_add.mp (Finset.mem_inter.mp hza).2
  obtain ⟨u',hu',v',hv',he'⟩:=Finset.mem_add.mp (Finset.mem_inter.mp hzx).2
  rw[Finset.mem_singleton.mp hv] at he
  rw[Finset.mem_singleton.mp hv'] at he'
  refine Finset.mem_add.mpr ⟨x,hx,u'-u,Finset.mem_sub.mpr ⟨u',hu',u,hu,rfl⟩,?_⟩
  have hh:=he.trans he'.symm
  rw[←add_sub_assoc,add_comm x u',←hh,add_comm u a,add_sub_cancel_right]
end
end R532
