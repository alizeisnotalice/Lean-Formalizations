module
public import R532.ActualWWUniformFiberDyadic

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact common multiplicity refinement for projections of all
finite rows of equal original degree. Two genuine logarithmic
pigeonholes pick the common fiber size and common number of
occupied coarse columns. No target-selected incidence estimate. -/
theorem ww_actual_uniform_projected_rows {X Y Z:Type*}[DecidableEq X][DecidableEq Y][DecidableEq Z]
    (P:Finset X)(hP:P.Nonempty)(V:X → Finset Y)(f:Y → Z){M:ℕ}(hM:0 < M)
    (hDeg:∀p∈P,(V p).card=M):
    ∃Q⊆P,∃W:X → Finset Z,∃S:X → Finset Y,∃μ m:ℕ,
      Q.Nonempty ∧ 0 < μ ∧ 0 < m ∧ P.card ≤ (Nat.log 2 M+1)*Q.card ∧ 
      M ≤ 2*(Nat.log 2 M+1)*μ*m ∧ 
      ∀p∈Q,S p⊆V p ∧ W p=(S p).image f ∧ (W p).card=m ∧ 
        ∀z∈W p,((S p).filter (fun y=>f y=z)).card=μ:=by
  classical
  have hInit:∀p∈P,∃T⊆V p,∃k:ℕ,k ≤ Nat.log 2 M ∧ 
      M ≤ 2*(Nat.log 2 M+1)*T.card ∧ ∀z∈T.image f,(T.filter (fun y=>f y=z)).card=2^k:=by
    intro p hp
    obtain ⟨T,hT,k,hk,hCard,hFib⟩:=ww_uniform_fiber_dyadic (V p) f M (fun z hz=>by
      rw [←hDeg p hp];exact Finset.card_filter_le _ _)
    exact ⟨T,hT,k,hk,by rwa [hDeg p hp] at hCard,hFib⟩
  choose T hT using hInit
  -- Make the chosen row available at every p, with a harmless empty
  -- value off P, then choose its actual dyadic multiplicity.
  let U:=fun p=>if hp:p∈P then T p hp else ∅
  have hU:∀p∈P,∃k:ℕ,U p⊆V p ∧ k ≤ Nat.log 2 M ∧ M ≤ 2*(Nat.log 2 M+1)*(U p).card ∧ 
    ∀z∈(U p).image f,((U p).filter (fun y=>f y=z)).card=2^k:=by
    intro p hp
    dsimp[U];rw [dif_pos hp]
    obtain ⟨hSub,k,hk,hC,hF⟩:=hT p hp
    exact ⟨k,hSub,hk,hC,hF⟩
  let k:=fun p=>if hp:p∈P then (hU p hp).choose else 0
  have hk:∀p∈P,U p⊆V p ∧ k p ≤ Nat.log 2 M ∧ M ≤ 2*(Nat.log 2 M+1)*(U p).card ∧ 
      ∀z∈(U p).image f,((U p).filter (fun y=>f y=z)).card=2^(k p):=by
    intro p hp
    dsimp[k];rw [dif_pos hp];exact (hU p hp).choose_spec
  let I:=Finset.range (Nat.log 2 M+1)
  let g:=fun j:ℕ=>(P.filter (fun p=>k p=j)).card
  have hI:I.Nonempty:=Finset.nonempty_range_iff.mpr (by dsimp[I];omega)
  have hPI:(↑P:Set X).MapsTo k I:=fun p hp=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hk p hp).2.1)
  have hSum:P.card=∑j∈I,g j:=Finset.card_eq_sum_card_fiberwise hPI
  obtain ⟨j,hj,hMass⟩:=ww_weighted_pigeonhole I hI g
  let Q:=P.filter (fun p=>k p=j)
  have hQsub:Q⊆P:=Finset.filter_subset _ _
  have hQP:P.card ≤ (Nat.log 2 M+1)*Q.card:=by
    rw [←hSum] at hMass
    simpa only [I,g,Finset.card_range] using hMass
  have hQ:Q.Nonempty:=Finset.card_pos.mp (by
    have hPos:=Finset.card_pos.mpr hP
    by_contra! h
    rw [show Q.card=0 by omega,mul_zero] at hQP
    omega)
  let μ:=2^j
  have hμ:0 < μ:=by dsimp[μ];positivity
  have hFiber:∀p∈Q,∀z∈(U p).image f,((U p).filter (fun y=>f y=z)).card=μ:=by
    intro p hp z hz
    have H:=(hk p (hQsub hp)).2.2.2 z hz
    rw [(Finset.mem_filter.mp hp).2] at H
    exact H
  have hUC:∀p∈Q,(U p).card=((U p).image f).card*μ:=by
    intro p hp
    rw [Finset.card_eq_sum_card_image f (U p),Finset.sum_congr rfl (hFiber p hp)]
    simp
  let D:=Q.image (fun p=>((U p).image f).card)
  have hD:D.Nonempty:=hQ.image _
  let m:=D.min' hD
  have hmMass:M ≤ 2*(Nat.log 2 M+1)*μ*m:=by
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp (Finset.min'_mem D hD)
    have H:=(hk p (hQsub hp)).2.2.1
    rw [hUC p hp,he] at H
    exact H.trans_eq (by ring)
  have hm:0 < m:=by
    by_contra! h
    rw [show m=0 by omega,mul_zero] at hmMass
    omega
  have hMin:∀p∈Q,m ≤ ((U p).image f).card:=fun p hp=>Finset.min'_le D _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
  let W:=fun p=>if hp:p∈Q then (Finset.exists_subset_card_eq (hMin p hp)).choose else ∅
  have hW:∀p∈Q,W p⊆(U p).image f ∧ (W p).card=m:=by
    intro p hp;dsimp[W];rw [dif_pos hp];exact (Finset.exists_subset_card_eq (hMin p hp)).choose_spec
  let S:=fun p=>(U p).filter (fun y=>f y∈W p)
  refine ⟨Q,hQsub,W,S,μ,m,hQ,hμ,hm,hQP,hmMass,?_⟩
  intro p hp
  refine ⟨(Finset.filter_subset _ _).trans (hk p (hQsub hp)).1,?_,(hW p hp).2,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨y,hy,hyz⟩:=Finset.mem_image.mp ((hW p hp).1 hz)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hyz.symm ▸ hz⟩,hyz⟩
    · intro hz
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
  · intro z hz
    have he:(S p).filter (fun y=>f y=z)=(U p).filter (fun y=>f y=z):=by
      ext y
      simp only [S,Finset.mem_filter]
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · intro h;exact ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩
    rw [he]
    exact hFiber p hp z ((hW p hp).1 hz)

end
end R532
