module
public import R532.ActualOS23ProjectionMany

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem os23_incidence_projection {n:ℕ}{C:ℝ}{p:GridPoint}{T:TubeLabel}
    (h:incidence (delta n) C p T):
    |regularProjection n (-os23SlopeReal n T.1) p.swap-gridY (delta n) T|≤C*delta n:=by
  unfold incidence at h
  unfold gridX gridY at h
  unfold regularProjection os23SlopeReal gridX gridY
  simp only [Prod.fst_swap,Prod.snd_swap]
  rwa [show -(delta n*(T.1:ℝ))*(delta n*(p.2:ℝ))+delta n*(p.1:ℝ)-delta n*(T.2:ℝ)=
    -(delta n*(T.1:ℝ)*(delta n*(p.2:ℝ))+delta n*(T.2:ℝ)-delta n*(p.1:ℝ)) by ring,abs_neg]

theorem os23_good_direction_tube_count {n M:ℕ}{s A C σ W:ℝ}(D:NiceConfig n s A C M)
    (hW:2*C≤W)(z:ℤ)(hPop:ℝ)
    (hDense:hPop≤((fiber D.P (fun p=>(D.rows p).image Prod.fst) z).card:ℝ))
    (hHigh:((projectionHigh n (-os23SlopeReal n z) W ((delta n)^(-σ)) (D.P.image Prod.swap)).card:ℝ)≤hPop/2):
    hPop/2≤((D.U.filter fun T=>T.1=z).card:ℝ)*(delta n)^(-σ):=by
  let θ:ℝ:= -os23SlopeReal n z
  let R:=fiber D.P (fun p=>(D.rows p).image Prod.fst) z
  let B:=R.filter fun p=>p.swap∈projectionHigh n θ W ((delta n)^(-σ)) (D.P.image Prod.swap)
  let G:=R\B
  let U:=D.U.filter fun T=>T.1=z
  let I:=fun T:TubeLabel=>G.filter fun p=>T∈D.rows p
  have hBS:B⊆R:=Finset.filter_subset _ _
  have hBC:(B.card:ℝ)≤hPop/2:=by
    have hh:B.image Prod.swap⊆projectionHigh n θ W ((delta n)^(-σ)) (D.P.image Prod.swap):=by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hq).2
    have hC:((B.image Prod.swap).card:ℝ)≤hPop/2:=(by exact_mod_cast Finset.card_le_card hh : (_:ℝ)≤_).trans hHigh
    rwa [Finset.card_image_of_injective _ os23_swap_inj] at hC
  have hGC:(G.card:ℝ)≥hPop/2:=by
    rw [show G.card=R.card-B.card from Finset.card_sdiff_of_subset hBS,Nat.cast_sub (Finset.card_le_card hBS)]
    linarith
  have hR_mem:∀p,p∈R ↔ p∈D.P ∧ z∈(D.rows p).image Prod.fst:=by
    intro p;unfold R fiber;simp only [Finset.mem_filter]
  have hGsub:G⊆D.P:=fun p hp=>((hR_mem p).mp (Finset.mem_sdiff.mp hp).1).1
  have hGgood:∀p∈G,p.swap∉projectionHigh n θ W ((delta n)^(-σ)) (D.P.image Prod.swap):=by
    intro p hp hh
    exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,hh⟩)
  have hCov:G⊆U.biUnion I:=by
    intro p hp
    have hz:z∈(D.rows p).image Prod.fst:=((hR_mem p).mp (Finset.mem_sdiff.mp hp).1).2
    obtain ⟨T,hT,hTz⟩:=Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨D.row_sub p (hGsub hp) hT,hTz⟩,Finset.mem_filter.mpr ⟨hp,hT⟩⟩
  have hI:∀T∈U,((I T).card:ℝ)≤(delta n)^(-σ):=by
    intro T hT
    by_cases hN:(I T).Nonempty
    · obtain ⟨p,hp⟩:=hN
      have hpG:p∈G:=(Finset.mem_filter.mp hp).1
      have hpHi:=hGgood p hpG
      have hpP:p.swap∈D.P.image Prod.swap:=Finset.mem_image_of_mem _ (hGsub hpG)
      have hM:((projectionNear n θ W (D.P.image Prod.swap) p.swap).card:ℝ)<(delta n)^(-σ):=by
        simpa only [projectionHigh,Finset.mem_filter,hpP,true_and,not_le] using hpHi
      have hTz:T.1=z:=(Finset.mem_filter.mp hT).2
      have hProj:∀q∈I T,|regularProjection n θ q.swap-gridY (delta n) T|≤C*delta n:=by
        intro q hq
        have hh:=os23_incidence_projection (D.row_inc q (hGsub (Finset.mem_filter.mp hq).1) T (Finset.mem_filter.mp hq).2).1
        rwa [hTz] at hh
      have hIncl:(I T).image Prod.swap⊆projectionNear n θ W (D.P.image Prod.swap) p.swap:=by
        intro q hq
        obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hGsub (Finset.mem_filter.mp hx).1),?_⟩
        have h:=abs_sub_le (regularProjection n θ x.swap) (gridY (delta n) T) (regularProjection n θ p.swap)
        rw [abs_sub_comm (gridY (delta n) T)] at h
        exact h.trans (by nlinarith [hProj x hx,hProj p hp,mul_le_mul_of_nonneg_right hW (delta_pos n).le])
      have hc:=Finset.card_le_card hIncl
      rw [Finset.card_image_of_injective _ os23_swap_inj] at hc
      exact ((by exact_mod_cast hc : (_:ℝ)≤_).trans hM.le)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hN,Finset.card_empty,Nat.cast_zero]
      exact Real.rpow_nonneg (delta_pos n).le _
  calc
    _ ≤ (G.card:ℝ):=hGC
    _ ≤ ((U.biUnion I).card:ℝ):=by exact_mod_cast Finset.card_le_card hCov
    _ ≤ ∑T∈U,((I T).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑_T∈U,(delta n)^(-σ):=Finset.sum_le_sum hI
    _ = _:=by simp [U]

end
end R532.OS29
