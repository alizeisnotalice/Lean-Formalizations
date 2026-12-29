module
public import R532.ActualWWLocalSegmentMultiplicity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Actual lifting of a refined coarser incidence relation. Every
selected coarse edge keeps its true original fine shade fiber.
Both mass and the exact antecedent of the physical line-segment
multiplicity bound are proved by finite maps. -/
theorem ww_actual_lift_coarse_selection {l M k:ℕ}{C K L:ℝ}(hK:0 < K)(hL:0 ≤ L)
    (R:Finset GridPoint)(V:GridPoint→Finset TubeLabel)(f:TubeLabel→TubeLabel)
    (E:NiceConfig l 0 1 C M)(D:NiceConfig l 0 1 C k)
    (hE:E.P=R.image (localLabel l))(hInj:Set.InjOn (localLabel l) (↑R:Set GridPoint))
    (hD:D.P⊆E.P)(hRows:∀p∈D.P,D.rows p⊆E.rows p)
    (hFib:∀p∈R,∀v∈E.rows (localLabel l p),K ≤ L*(((V p).filter (fun T=>f T=v)).card:ℝ)):
    ∃Y:GridPoint→Finset TubeLabel,
      (∀p∈R,Y p⊆V p) ∧
      K*(k:ℝ)*D.P.card ≤ L*(∑p∈R,((Y p).card:ℝ)) ∧
      (∀p∈R,∀T∈Y p,K ≤ L*(((Y p).filter (fun U=>f U=f T)).card:ℝ)) ∧
      ∀v:TubeLabel,
        (R.filter (fun p=>∃T∈Y p,f T=v)).card ≤ (fiber D.P D.rows v).card:=by
  classical
  let Y:=fun p:GridPoint=>if localLabel l p∈D.P then (V p).filter (fun T=>f T∈D.rows (localLabel l p)) else ∅
  let R':=R.filter (fun p=>localLabel l p∈D.P)
  have hR'Img:R'.image (localLabel l)=D.P:=by
    ext p;constructor
    · intro hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp;exact (Finset.mem_filter.mp hq).2
    · intro hp
      have hpE:=hD hp
      rw[hE] at hpE
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hpE
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq,hp⟩)
  have hR'Card:R'.card=D.P.card:=by
    rw[←hR'Img,Finset.card_image_of_injOn (fun p hp q hq he=>hInj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he)]
  have hY:∀p∈R',Y p=(V p).filter (fun T=>f T∈D.rows (localLabel l p)):=by
    intro p hp;dsimp[Y];rw[if_pos (Finset.mem_filter.mp hp).2]
  have hYsub:∀p∈R,Y p⊆V p:=by
    intro p hp
    dsimp[Y]
    split
    · exact Finset.filter_subset _ _
    · exact Finset.empty_subset _
  have hYC:∀p∈R',K*k ≤ L*((Y p).card:ℝ):=by
    intro p hp
    obtain ⟨hpR,hpD⟩:=Finset.mem_filter.mp hp
    have hF:∀v∈D.rows (localLabel l p),(Y p).filter (fun T=>f T=v)=(V p).filter (fun T=>f T=v):=by
      intro v hv
      rw[hY p hp]
      ext T;simp only [Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hT,he⟩;exact ⟨⟨hT,he.symm ▸ hv⟩,he⟩
    have hImg:D.rows (localLabel l p)⊆(Y p).image f:=by
      intro v hv
      have H:=hFib p hpR v (hRows (localLabel l p) hpD hv)
      rw[←hF v hv] at H
      have hC:0 < ((Y p).filter (fun T=>f T=v)).card:=by
        by_contra! h
        rw[show ((Y p).filter (fun T=>f T=v)).card=0 by omega,Nat.cast_zero,mul_zero] at H
        exact (not_lt_of_ge H) hK
      obtain ⟨T,hT⟩:=Finset.card_pos.mp hC
      obtain ⟨hT,he⟩:=Finset.mem_filter.mp hT
      exact Finset.mem_image.mpr ⟨T,hT,he⟩
    calc
      _=∑v∈D.rows (localLabel l p),K:=by simp[nsmul_eq_mul,D.row_card (localLabel l p) hpD,mul_comm]
      _ ≤ ∑v∈D.rows (localLabel l p),L*(((Y p).filter (fun T=>f T=v)).card:ℝ):=by
        apply Finset.sum_le_sum
        intro v hv
        rw[hF v hv]
        exact hFib p hpR v (hRows _ hpD hv)
      _ ≤ ∑v∈(Y p).image f,L*(((Y p).filter (fun T=>f T=v)).card:ℝ):=
        Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _=>by positivity)
      _ = L*(Y p).card:=by rw[←Finset.mul_sum,←Nat.cast_sum,←Finset.card_eq_sum_card_image f (Y p)]
  refine ⟨Y,hYsub,?_,?_,?_⟩
  · calc
      _=∑p∈R',K*k:=by simp[nsmul_eq_mul,hR'Card];ring
      _ ≤ ∑p∈R',L*((Y p).card:ℝ):=Finset.sum_le_sum hYC
      _ ≤ ∑p∈R,L*((Y p).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _=>by positivity)
      _=_:=by rw[Finset.mul_sum]
  · intro p hp T hT
    have hpD:localLabel l p∈D.P:=by
      by_contra! h
      dsimp[Y] at hT;rw[if_neg h] at hT
      exact Finset.notMem_empty T hT
    have hYe:=hY p (Finset.mem_filter.mpr ⟨hp,hpD⟩)
    have hT':f T∈D.rows (localLabel l p):=by
      rw[hYe] at hT;exact (Finset.mem_filter.mp hT).2
    have he:(Y p).filter (fun U=>f U=f T)=(V p).filter (fun U=>f U=f T):=by
      rw[hYe]
      ext U;simp only [Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hU,he⟩;exact ⟨⟨hU,he.symm ▸ hT'⟩,he⟩
    rw[he]
    exact hFib p hp (f T) (hRows _ hpD hT')
  · intro v
    let W:=R.filter (fun p=>∃T∈Y p,f T=v)
    have hW:W.image (localLabel l)⊆fiber D.P D.rows v:=by
      intro q hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      obtain ⟨hpR,T,hT,he⟩:=Finset.mem_filter.mp hp
      have hpD:localLabel l p∈D.P:=by
        by_contra! h
        dsimp[Y] at hT;rw[if_neg h] at hT
        exact Finset.notMem_empty T hT
      rw[hY p (Finset.mem_filter.mpr ⟨hpR,hpD⟩)] at hT
      have hT':f T∈D.rows (localLabel l p):=(Finset.mem_filter.mp hT).2
      simp only [fiber,Finset.mem_filter]
      exact ⟨hpD,he ▸ hT'⟩
    have hWInj:Set.InjOn (localLabel l) (↑W:Set GridPoint):=fun p hp q hq he=>
      hInj (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 he
    exact (Finset.card_image_of_injOn hWInj).symm.le.trans (Finset.card_le_card hW)

end
end R532.OS29
