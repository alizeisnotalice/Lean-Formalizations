module
public import R532.ActualRWNestedUniformIncidence

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwLocalAssigned (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(V:ℕ)(q:ℤ×ℤ):Finset ((ℤ×ℤ)×(ℤ×ℤ)):=
  R.filter (fun x=>rwParent V x.1=q)

theorem rwLocalAssigned_row (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(V:ℕ){p q:ℤ×ℤ}
    (hp:rwParent V p=q):rwTubeRow (rwLocalAssigned R V q) p=rwTubeRow R p:=by
  ext t
  simp only [rwTubeRow_mem_iff,rwLocalAssigned,Finset.mem_filter,hp,and_true]

theorem rwLocalAssigned_degree (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(V:ℕ)(q t:ℤ×ℤ):
    rwTubeDegree (rwLocalAssigned R V q) t=(R.filter (fun x=>x.2=t∧ rwParent V x.1=q)).card:=by
  unfold rwTubeDegree rwLocalAssigned
  congr 1
  ext x
  simp only [Finset.mem_filter]
  tauto

/-- Genuine local incidence deletion directly measured against the whole
original configuration, so later arbitrary refinements need no extra
pointwise lower row degree or hypothetical multiplicity. -/
theorem rwLocalAssigned_bad_bound (N:ℕ){V:ℕ}(hV:0<V)
    {s K M H:ℝ}(hs0:0≤ s)(hs1:s≤ 1)(hK:1≤ K)(hM:0≤ M)(hH:0< H)
    (P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hP:∀p∈P,rwCell (rwScale 2 N) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hInc:∀x∈R,x.1∈P∧rwIncident (rwScale 2 N) x.1 x.2)
    (hT:∀t∈R.image Prod.snd,-1≤rwScale 2 N*t.1∧rwScale 2 N*((t.1:ℝ)+1)≤1)
    (hPG:rwLocalKatzTaoCount P (rwScale 2 N) ((V:ℝ)*rwScale 2 N) s K)
    (hTG:∀p∈P,rwBallDensity (rwTubeRow R p) (rwScale 2 N) s K)
    (hRow:∀p∈P,((rwTubeRow R p).card:ℝ)≤ M):
    ((R.filter (fun x=>H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ))).card:ℝ)≤
      (1/H)*(600*K^2*M*(N+1))*P.card:=by
  let δ:=rwScale 2 N
  let Δ:=(V:ℝ)*δ
  let Q:=P.image (rwParent V)
  let Pq(q:ℤ×ℤ):Finset (ℤ×ℤ):=P.filter (fun p=>rwParent V p=q)
  let Bad:=R.filter (fun x=>H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ))
  have hδ:0<δ:=rwScale_pos (by norm_num) N
  have hΔ:δ≤Δ:=by
    dsimp[Δ]
    have h:1≤(V:ℝ):=by exact_mod_cast hV
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hδ.le
  have hMap:(↑Bad:Set ((ℤ×ℤ)×(ℤ×ℤ))).MapsTo (fun x=>rwParent V x.1) Q:=by
    intro x hx
    exact Finset.mem_image_of_mem _ (hInc x (Finset.mem_filter.mp hx).1).1
  have hBad(q:ℤ×ℤ):Bad.filter (fun x=>rwParent V x.1=q)=rwBadIncidences (rwLocalAssigned R V q) H:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxB,hq⟩:=Finset.mem_filter.mp hx
      obtain ⟨hxR,hB⟩:=Finset.mem_filter.mp hxB
      have hxF:x∈rwLocalAssigned R V q:=Finset.mem_filter.mpr ⟨hxR,hq⟩
      have hBound:H<(rwTubeDegree (rwLocalAssigned R V q) x.2:ℝ):=by rwa [hq] at hB
      exact Finset.mem_filter.mpr ⟨hxF,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxF,hBound⟩⟩
    · intro hx
      obtain ⟨hxF,hBad⟩:=Finset.mem_filter.mp hx
      obtain ⟨hxR,hq⟩:=Finset.mem_filter.mp hxF
      have hB:= (Finset.mem_filter.mp hBad).2
      have hBound:H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ):=by rwa [hq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxR,hBound⟩,hq⟩
  have hLoc(q:ℤ×ℤ):
      ((rwBadIncidences (rwLocalAssigned R V q) H).card:ℝ)≤
        (1/H)*(600*K^2*M*(N+1))*(Pq q).card:=by
    let F:=rwLocalAssigned R V q
    have hPoint:∀x∈F,x.1∈Pq q∧ rwIncident δ x.1 x.2:=by
      intro x hx
      obtain ⟨hxR,hxq⟩:=Finset.mem_filter.mp hx
      exact ⟨Finset.mem_filter.mpr ⟨(hInc x hxR).1,hxq⟩,(hInc x hxR).2⟩
    have hLocal:∀p∈Pq q,rwCell δ p⊆Icc (Δ*q.1) (Δ*q.1+Δ) ×ˢ Icc (Δ*q.2) (Δ*q.2+Δ):=by
      intro p hp z hz
      have he:=rwCell_parent hδ hV p hz
      rw [(Finset.mem_filter.mp hp).2] at he
      exact ⟨⟨he.1.1,by linarith [he.1.2]⟩,⟨he.2.1,by linarith [he.2.2]⟩⟩
    have hPGq:rwLocalKatzTaoCount (Pq q) δ Δ s K:=by
      intro z r hr hrd
      have hSub:rwMeetingCells (Pq q) δ r z⊆rwMeetingCells P δ r z:=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤_).trans (hPG z r hr hrd)
    have hGlobal:=rwLocalKatzTao_global hδ hΔ hs0 (zero_le_one.trans hK) (Pq q)
      (Δ*q.1,Δ*q.2) hLocal hPGq
    have hE:=rw_actual_pair_energy N hs0 hs1 hK hM (Pq q) F
      (fun p hp=>hP p (Finset.mem_filter.mp hp).1) hPoint
      (fun t ht=>hT t (Finset.image_subset_image (Finset.filter_subset _ _) ht)) hGlobal
      (fun p hp=>by rw [rwLocalAssigned_row R V (Finset.mem_filter.mp hp).2];exact hTG p (Finset.mem_filter.mp hp).1)
      (fun p hp=>by rw [rwLocalAssigned_row R V (Finset.mem_filter.mp hp).2];exact hRow p (Finset.mem_filter.mp hp).1)
    rw [rwTupleEnergy_eq F (Pq q) (fun x hx=>(hPoint x hx).1)] at hE
    exact (rwBadIncidences_card F hH).trans ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by ring))
  change (Bad.card:ℝ)≤_
  rw [Finset.card_eq_sum_card_fiberwise hMap,Nat.cast_sum]
  simp_rw [hBad]
  calc
    _≤∑q∈Q,(1/H)*(600*K^2*M*(N+1))*(Pq q).card:=Finset.sum_le_sum (fun q hq=>hLoc q)
    _=_:=by
      rw [←Finset.mul_sum,←Nat.cast_sum,←Finset.card_eq_sum_card_image (rwParent V) P]

/-- Deleting the actual high multiplicity local incidences from any
retained subrelation loses at most their original global count. -/
theorem rwLocalAssigned_prune (V:ℕ)(R R₀:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR:R₀⊆R)(H:ℝ)(hH:0≤H):
    ∃R'⊆R₀,
      (R₀.card:ℝ)≤R'.card+(R.filter (fun x=>H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ))).card∧
      ∀t q,((R'.filter (fun x=>x.2=t∧rwParent V x.1=q)).card:ℝ)≤H:=by
  let R':=R₀.filter (fun x=>(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ)≤H)
  let B:=R₀.filter (fun x=>¬(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ)≤H)
  have hCard:R'.card+B.card=R₀.card:=Finset.card_filter_add_card_filter_not _
  have hB:B⊆R.filter (fun x=>H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ)):=by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hR (Finset.mem_filter.mp hx).1,lt_of_not_ge (Finset.mem_filter.mp hx).2⟩
  refine ⟨R',Finset.filter_subset _ _,?_,?_⟩
  · exact_mod_cast (hCard ▸ Nat.add_le_add_left (Finset.card_le_card hB) R'.card :
      R₀.card≤R'.card+(R.filter (fun x=>H<(rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ))).card)
  · intro t q
    let I:=R'.filter (fun x=>x.2=t∧rwParent V x.1=q)
    change (I.card:ℝ)≤H
    by_cases hI:I.Nonempty
    · obtain ⟨x,hx⟩:=hI
      obtain ⟨hxR,hxt,hxq⟩:=Finset.mem_filter.mp hx
      have hBound: (rwTubeDegree (rwLocalAssigned R V q) t:ℝ)≤H:=by
        have h: (rwTubeDegree (rwLocalAssigned R V (rwParent V x.1)) x.2:ℝ)≤H:=(Finset.mem_filter.mp hxR).2
        rwa [hxq,hxt] at h
      rw [rwLocalAssigned_degree] at hBound
      exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans hR)) : (_:ℝ)≤_).trans hBound
    · rw [Finset.not_nonempty_iff_eq_empty.mp hI,Finset.card_empty,Nat.cast_zero]
      exact hH

end
end R532
