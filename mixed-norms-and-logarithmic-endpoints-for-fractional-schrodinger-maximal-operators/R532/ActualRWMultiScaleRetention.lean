module
public import R532.OS29.ScaleProduct
public import R532.ActualRWBranchAssembly

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem rwMulti_coarse_comp (a b:ℕ)(p:GridPoint):
    coarseLabel a (coarseLabel b p)=coarseLabel (b+a) p:=by
  unfold coarseLabel
  rw [gridBase_add]
  apply Prod.ext <;> simp only
  · exact Int.ediv_ediv_of_nonneg (gridBase_pos b).le
  · exact Int.ediv_ediv_of_nonneg (gridBase_pos b).le

theorem rwMulti_coarse_image (a b:ℕ)(P:Finset GridPoint):
    (P.image (coarseLabel b)).image (coarseLabel a)=P.image (coarseLabel (b+a)):=by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p hp
  exact rwMulti_coarse_comp a b p

theorem rwMulti_pointFiber_subset (m:ℕ){P Q:Finset GridPoint}(h:Q⊆P)(q:GridPoint):
    pointFiber m Q q⊆pointFiber m P q:=Finset.filter_subset_filter _ h

theorem rwMulti_coarse_zero (p:GridPoint):coarseLabel 0 p=p:=by
  simp [coarseLabel,gridBase]

theorem rwMulti_local_of_root (n:ℕ){p:GridPoint}(hp:inBox n p):
    localLabel n p=p:=by
  obtain ⟨hx,hx',hy,hy'⟩:=hp
  apply Prod.ext
  · exact Int.emod_eq_of_lt hx hx'
  · exact Int.emod_eq_of_lt hy hy'

theorem rwMulti_root_zero (n:ℕ){p:GridPoint}(hp:inBox n p):
    coarseLabel n p=(0,0):=by
  obtain ⟨hx,hx',hy,hy'⟩:=hp
  apply Prod.ext
  · exact Int.ediv_eq_zero_of_lt hx hx'
  · exact Int.ediv_eq_zero_of_lt hy hy'

def rwMultiUniform (P:Finset GridPoint)(m:ℕ):Prop:=
    ∃b:ℕ,0 < b ∧ ∀q∈P.image (coarseLabel m),(pointFiber m P q).card=b

/-- Genuine finite equal-fiber reference at the physical scale m. -/
theorem rwMultiUniform_rw (P:Finset GridPoint)(m:ℕ):
    rwMultiUniform P m ↔ R532.rwUniformAt P (2^m):=by
  have he:coarseLabel m=R532.rwParent (2^m):=by
    funext p
    simp [coarseLabel,gridBase,R532.rwParent]
  simp only [rwMultiUniform,R532.rwUniformAt,pointFiber,he]

theorem rwMulti_reference_card {P:Finset GridPoint}{m b:ℕ}
    (h:∀q∈P.image (coarseLabel m),(pointFiber m P q).card=b):
    P.card=(P.image (coarseLabel m)).card*b:=by
  rw [Finset.card_eq_sum_card_image (coarseLabel m) P]
  exact Finset.sum_const_nat h

/-- Point restriction preserves all actual tube data and row counts. -/
def rwMultiRestrictNice {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)
    (P:Finset GridPoint)(hP:P⊆D.P)(hP0:P.Nonempty):NiceConfig n s A C M where
  P:=P;U:=D.U;rows:=D.rows;P_pos:=hP0
  P_box:=fun p hp=>D.P_box p (hP hp)
  row_sub:=fun p hp=>D.row_sub p (hP hp)
  row_card:=fun p hp=>D.row_card p (hP hp)
  row_nc:=fun p hp=>D.row_nc p (hP hp)
  row_inc:=fun p hp=>D.row_inc p (hP hp)

/-- Before splitting, select parents with a genuine dense fine fiber.
Under a uniform reference and loss L, this costs at most 2L in
parent cardinality and leaves at least a 1/(2L) fraction of each
selected reference fiber. No incidence premise changes under restriction. -/
theorem rwMulti_dense_reference {n m M:ℕ}{s A C L:ℝ}(hL:1≤L)
    (D:NiceConfig (n+m) s A C M)(P₀:Finset GridPoint)(hPsub:D.P⊆P₀)
    (hUniform:rwMultiUniform P₀ m)(hMass:(P₀.card:ℝ)≤L*D.P.card):
    ∃Q:Finset GridPoint,∃P:Finset GridPoint,∃hP:P⊆D.P,∃hP0:P.Nonempty,
      (P.image (coarseLabel m))=Q ∧ Q⊆P₀.image (coarseLabel m) ∧
      ((P₀.image (coarseLabel m)).card:ℝ)≤2*L*Q.card ∧
      (∀q∈Q,((pointFiber m P₀ q).card:ℝ)≤2*L*(pointFiber m P q).card) :=by
  obtain ⟨b,hb,hFiber⟩:=hUniform
  let Q₀:=P₀.image (coarseLabel m)
  have hQ0:Q₀.Nonempty:=(D.P_pos.mono hPsub).image _
  have hLp:0 < L:=by linarith
  have hbp:0 < (b:ℝ):=by exact_mod_cast hb
  let w:=fun q=>((pointFiber m D.P q).card:ℝ)
  have hW:∀q∈Q₀,w q≤b:=by
    intro q hq
    rw [←hFiber q hq]
    change ((pointFiber m D.P q).card:ℝ) ≤ _
    exact_mod_cast Finset.card_le_card (rwMulti_pointFiber_subset m hPsub q)
  have hSum:(D.P.card:ℝ)=∑q∈Q₀,w q:=by
    have hs:D.P.image (coarseLabel m)⊆Q₀:=Finset.image_subset_image hPsub
    rw [Finset.card_eq_sum_card_image (coarseLabel m) D.P,Nat.cast_sum]
    change (∑q∈D.P.image (coarseLabel m),w q)=_
    apply Finset.sum_subset hs
    intro q hq hn
    have h:pointFiber m D.P q=∅:=by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp',he⟩:=Finset.mem_filter.mp hp
      exact hn (Finset.mem_image.mpr ⟨p,hp',he⟩)
    simp [w,h]
  let Q:=Q₀.filter (fun q=>((b:ℝ)/(2*L))≤w q)
  have hQsub:Q⊆Q₀:=Finset.filter_subset _ _
  have hQwt:∑q∈Q₀,w q≤(Q.card:ℝ)*b+(Q₀.card:ℝ)*(b/(2*L)):=by
    rw [←Finset.sum_filter_add_sum_filter_not Q₀ (fun q=>((b:ℝ)/(2*L))≤w q) w]
    apply add_le_add
    · exact (Finset.sum_le_sum fun q hq=>hW q (Finset.mem_filter.mp hq).1).trans_eq (by simp [Q,nsmul_eq_mul])
    · calc
        _ ≤ ∑_q∈Q₀.filter (fun q=> ¬ ((b:ℝ)/(2*L))≤w q),b/(2*L):=
          Finset.sum_le_sum fun q hq=>(lt_of_not_ge (Finset.mem_filter.mp hq).2).le
        _ ≤ _:=by
          rw [Finset.sum_const,nsmul_eq_mul]
          gcongr
          exact Finset.filter_subset _ _
  have hQmass:(Q₀.card:ℝ)≤2*L*Q.card:=by
    have hwcard:(P₀.card:ℝ)=(Q₀.card:ℝ)*b:=by exact_mod_cast rwMulti_reference_card hFiber
    rw [hwcard,hSum] at hMass
    have hh: (Q₀.card:ℝ)*b ≤ L*((Q.card:ℝ)*b+(Q₀.card:ℝ)*(b/(2*L))):=
      hMass.trans (mul_le_mul_of_nonneg_left hQwt hLp.le)
    have he:L*((Q.card:ℝ)*b+(Q₀.card:ℝ)*(b/(2*L))) =
        L*(Q.card:ℝ)*b+(Q₀.card:ℝ)*b/2:=by field_simp
    rw [he] at hh
    apply (mul_le_mul_iff_of_pos_right hbp).mp
    linarith only [hh]
  have hQpos:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    have h:=Finset.card_pos.mpr hQ0
    have h1:0<(Q₀.card:ℝ):=by exact_mod_cast h
    have h0:Q.card=0:=by omega
    rw [h0,Nat.cast_zero,mul_zero] at hQmass
    linarith
  let P:=D.P.filter (fun p=>coarseLabel m p∈Q)
  have hP:P⊆D.P:=Finset.filter_subset _ _
  have hQimg:P.image (coarseLabel m)=Q:=by
    ext q
    constructor
    · rintro h;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h;exact (Finset.mem_filter.mp hp).2
    · intro hq
      have hqwt:0<w q:=(by positivity : 0<(b:ℝ)/(2*L)).trans_le (Finset.mem_filter.mp hq).2
      have hqcard:0<(pointFiber m D.P q).card:=by
        change 0<((pointFiber m D.P q).card:ℝ) at hqwt
        exact_mod_cast hqwt
      obtain ⟨p,hp⟩:=Finset.card_pos.mp hqcard
      obtain ⟨hpD,he⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hpD,he.symm ▸ hq⟩,he⟩
  have hP0:P.Nonempty:=by
    obtain ⟨q,hq⟩:=hQpos
    rw [←hQimg] at hq
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
    exact ⟨p,hp⟩
  refine ⟨Q,P,hP,hP0,hQimg,hQsub,hQmass,?_⟩
  intro q hq
  have he:pointFiber m P q=pointFiber m D.P q:=by
    ext p;simp only [pointFiber,P,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hq⟩,h.2⟩⟩
  rw [hFiber q (hQsub hq),he]
  exact (div_le_iff₀ (by positivity : 0<2*L)).1 (Finset.mem_filter.mp hq).2 |>.trans_eq (by ring)

end
end R532.OS29
