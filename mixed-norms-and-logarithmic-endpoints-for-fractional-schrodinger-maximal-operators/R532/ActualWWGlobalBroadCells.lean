module
public import R532.ActualWWLocalLayerLift

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Exact narrow/broad partition of a genuine variable-row physical
shade. At least half the actual incidence mass is retained, without
changing the local chart family before determining broadness. -/
theorem ww_actual_variable_broad_narrow (d α:ℝ)(P:Finset GridPoint)(Y:GridPoint→Finset TubeLabel):
    ∃U⊆P.biUnion Y,(∑p∈P,((Y p).card:ℝ))/2 ≤ ∑p∈P,(((Y p)∩U).card:ℝ) ∧
      ((∀v∈U,wwNarrowFiber d (2*α) P Y v)∨
      ∀v∈U,∀p∈fiber P Y v,∃q∈fiber P Y v,α < |gridY d p-gridY d q|):=by
  let U:=P.biUnion Y
  let N:=U.filter (wwNarrowFiber d (2*α) P Y)
  let B:=U.filter (fun v=>¬wwNarrowFiber d (2*α) P Y v)
  have hMass:∀p∈P,((Y p∩N).card:ℝ)+((Y p∩B).card:ℝ)=(Y p).card:=by
    intro p hp
    have hYN:Y p∩N=(Y p).filter (wwNarrowFiber d (2*α) P Y):=by
      ext v;simp only [N,Finset.mem_inter,Finset.mem_filter]
      constructor
      · tauto
      · rintro ⟨hv,h⟩;exact ⟨hv,Finset.mem_biUnion.mpr ⟨p,hp,hv⟩,h⟩
    have hYB:Y p∩B=(Y p).filter (fun v=>¬wwNarrowFiber d (2*α) P Y v):=by
      ext v;simp only [B,Finset.mem_inter,Finset.mem_filter]
      constructor
      · tauto
      · rintro ⟨hv,h⟩;exact ⟨hv,Finset.mem_biUnion.mpr ⟨p,hp,hv⟩,h⟩
    rw[hYN,hYB]
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=Y p) (wwNarrowFiber d (2*α) P Y)
  have hSum:(∑p∈P,((Y p∩N).card:ℝ))+(∑p∈P,((Y p∩B).card:ℝ))=∑p∈P,((Y p).card:ℝ):=by
    rw[←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hMass
  by_cases hN:(∑p∈P,((Y p).card:ℝ))/2 ≤ ∑p∈P,((Y p∩N).card:ℝ)
  · exact ⟨N,Finset.filter_subset _ _,hN,Or.inl (fun v hv=>(Finset.mem_filter.mp hv).2)⟩
  · refine ⟨B,Finset.filter_subset _ _,by linarith,Or.inr ?_⟩
    intro v hv p hp
    obtain ⟨q,hq,h⟩:=ww_actual_broad_partner P Y v (Finset.mem_filter.mp hv).2 p hp
    exact ⟨q,hq,by linarith⟩

theorem WWGlobalCellFrame.row_sum {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C):
    (∑p∈P,((G.Z p).card:ℝ))=∑Q∈(wwPhysicalCells n P Y).attach,(((G.F Q).R.card:ℝ)*k):=by
  let U:=wwPhysicalCells n P Y
  have hRow:∀p∈P,(G.Z p).card=∑Q∈U,(wwPhysicalCellRow n G.Z Q p).card:=by
    intro p hp
    simpa only [wwPhysicalCellRow,Finset.sum_const_nat,mul_one] using
      (Finset.sum_fiberwise_of_maps_to (fun T hT=>show coarseLabel n T∈U from
        Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,G.Z_sub p hp hT⟩)) (fun _=>1:TubeLabel→ℕ)).symm
  calc
    _=∑p∈P,∑Q∈U,((wwPhysicalCellRow n G.Z Q p).card:ℝ):=by
      apply Finset.sum_congr rfl
      intro p hp;rw[←Nat.cast_sum,hRow p hp]
    _=∑Q∈U,∑p∈P,((wwPhysicalCellRow n G.Z Q p).card:ℝ):=Finset.sum_comm
    _=∑Q∈U.attach,∑p∈P,((wwPhysicalCellRow n G.Z Q.val p).card:ℝ):=(Finset.sum_attach U _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro Q hQ
      let R:=(G.F Q).R
      have hR:R⊆P:=(G.F Q).R_sub.trans (Finset.filter_subset _ _)
      rw[Finset.sum_congr rfl (fun p hp=>show ((wwPhysicalCellRow n G.Z Q.val p).card:ℝ)=if p∈R then (k:ℝ) else 0 by
        rw[G.Z_cell Q p hp]
        by_cases h:p∈R
        · change p∈(G.F Q).R at h;rw[if_pos h,if_pos h,(G.F Q).Z_card p h]
        · change ¬p∈(G.F Q).R at h;rw[if_neg h,if_neg h,Finset.card_empty,Nat.cast_zero])]
      rw[←Finset.sum_filter,show P.filter (fun p=>p∈R)=R by ext p;simp only [Finset.mem_filter];exact ⟨And.right,fun hp=>⟨hR hp,hp⟩⟩]
      simp[R,nsmul_eq_mul]

/-- The broad alternative uses actual original partner lines.
At least a quarter of the complete retained fine incidence mass
lies in local physical cells each having one genuine broad
reference row of at least one quarter its original local degree.
All original layers stay in the cell; the broad subset is used
only to force the actual common lower-cover estimate. -/
theorem ww_actual_global_broad_cells {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C α:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C)(hk:0 < k)
    (U:Finset TubeLabel)(hU:U⊆P.biUnion G.Z)
    (hMass:(∑p∈P,((G.Z p).card:ℝ))/2 ≤ ∑p∈P,(((G.Z p)∩U).card:ℝ))
    (hBroad:∀T∈U,∀p∈fiber P G.Z T,∃q∈fiber P G.Z T,α < |gridY (delta (n+l)) p-gridY (delta (n+l)) q|):
    ∃B:Finset (wwPhysicalCells n P Y),
      (∑p∈P,((G.Z p).card:ℝ))/4 ≤ ∑Q∈B,(((G.F Q).R.card:ℝ)*k) ∧
      ∀Q∈B,∃p∈(G.F Q).R,∃S⊆(G.F Q).Z p,
        S.Nonempty∧(k:ℝ) ≤ 4*S.card∧
        ∀T∈S,∃q∈(G.F Q).R,T∈(G.F Q).Z q∧
          α ≤ |gridY (delta (n+l)) q-gridY (delta (n+l)) p|:=by
  classical
  let Qs:Finset (wwPhysicalCells n P Y):=Finset.univ
  let w:=fun Q:wwPhysicalCells n P Y=>∑p∈(G.F Q).R,(((G.F Q).Z p∩U).card:ℝ)
  let M:=fun Q:wwPhysicalCells n P Y=>((G.F Q).R.card:ℝ)*k
  have hRow:∀p∈P,((G.Z p∩U).card:ℝ)=∑Q∈wwPhysicalCells n P Y,((wwPhysicalCellRow n (fun p=>G.Z p∩U) Q p).card:ℝ):=by
    intro p hp
    have H:∀T∈G.Z p∩U,coarseLabel n T∈wwPhysicalCells n P Y:=fun T hT=>
      Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,G.Z_sub p hp (Finset.mem_inter.mp hT).1⟩)
    rw[←Nat.cast_sum]
    exact_mod_cast (by
      simpa only [wwPhysicalCellRow,Finset.sum_const_nat,mul_one] using (Finset.sum_fiberwise_of_maps_to H (fun _=>1:TubeLabel→ℕ)).symm :
      (G.Z p∩U).card=∑Q∈wwPhysicalCells n P Y,(wwPhysicalCellRow n (fun p=>G.Z p∩U) Q p).card)
  have hEq:∑p∈P,((G.Z p∩U).card:ℝ)=∑Q∈Qs,w Q:=by
    rw[Finset.sum_congr rfl hRow,Finset.sum_comm]
    rw[←Finset.sum_attach (wwPhysicalCells n P Y) (fun Q=>∑p∈P,((wwPhysicalCellRow n (fun p=>G.Z p∩U) Q p).card:ℝ))]
    change (∑Q∈Qs,∑p∈P,((wwPhysicalCellRow n (fun p=>G.Z p∩U) Q.val p).card:ℝ))=_
    apply Finset.sum_congr rfl
    intro Q hQ
    let R:=(G.F Q).R
    have hR:R⊆P:=(G.F Q).R_sub.trans (Finset.filter_subset _ _)
    have hCell:∀p∈P,wwPhysicalCellRow n (fun p=>G.Z p∩U) Q.val p=wwPhysicalCellRow n G.Z Q.val p∩U:=by
      intro p hp;ext T;simp only [wwPhysicalCellRow,Finset.mem_filter,Finset.mem_inter];tauto
    rw[Finset.sum_congr rfl (fun p hp=>show ((wwPhysicalCellRow n (fun p=>G.Z p∩U) Q.val p).card:ℝ)=if p∈R then (((G.F Q).Z p∩U).card:ℝ) else 0 by
      rw[hCell p hp,G.Z_cell Q p hp]
      by_cases h:p∈R
      · change p∈(G.F Q).R at h;rw[if_pos h,if_pos h]
      · change ¬p∈(G.F Q).R at h;rw[if_neg h,if_neg h,Finset.empty_inter,Finset.card_empty,Nat.cast_zero])]
    rw[←Finset.sum_filter,show P.filter (fun p=>p∈R)=R by ext p;simp only [Finset.mem_filter];exact ⟨And.right,fun hp=>⟨hR hp,hp⟩⟩]
  have hSum:(∑p∈P,((G.Z p).card:ℝ))=∑Q∈Qs,M Q:=G.row_sum
  have hW:∀Q∈Qs,w Q≤M Q:=by
    intro Q hQ
    dsimp[w,M]
    calc
      _ ≤ ∑p∈(G.F Q).R,(k:ℝ):=Finset.sum_le_sum (fun p hp=>by
        exact_mod_cast ((Finset.card_le_card (Finset.inter_subset_left : (G.F Q).Z p∩U⊆(G.F Q).Z p)).trans_eq ((G.F Q).Z_card p hp)))
      _=_:=by simp[nsmul_eq_mul]
  let B:=Qs.filter (fun Q=>M Q ≤ 4*w Q)
  let C:=Qs.filter (fun Q=>¬M Q ≤ 4*w Q)
  have hPart:B∪C=Qs:=by ext Q;simp only [B,C,Finset.mem_union,Finset.mem_filter];tauto
  have hDisj:Disjoint B C:=by rw[Finset.disjoint_left];intro Q hQ hQ';exact (Finset.mem_filter.mp hQ').2 (Finset.mem_filter.mp hQ).2
  have hWsum:(∑Q∈B,w Q)+(∑Q∈C,w Q)=∑Q∈Qs,w Q:=by rw[←Finset.sum_union hDisj,hPart]
  have hMsum:(∑Q∈B,M Q)+(∑Q∈C,M Q)=∑Q∈Qs,M Q:=by rw[←Finset.sum_union hDisj,hPart]
  have hC:∑Q∈C,w Q ≤ (∑Q∈C,M Q)/4:=by
    rw[div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro Q hQ
    linarith [(Finset.mem_filter.mp hQ).2]
  have hWB:∑Q∈B,w Q≤∑Q∈B,M Q:=Finset.sum_le_sum (fun Q hQ=>hW Q (Finset.mem_filter.mp hQ).1)
  have hMC:0≤∑Q∈C,M Q:=Finset.sum_nonneg (fun _ _=>by dsimp[M];positivity)
  refine ⟨B,?_,?_⟩
  · rw[hSum] at hMass ⊢
    rw[hEq] at hMass
    linarith
  · intro Q hQ
    have hQgood: M Q ≤ 4*w Q:=(Finset.mem_filter.mp hQ).2
    obtain ⟨p,hp,hMax⟩:=ww_weighted_pigeonhole (G.F Q).R (G.F Q).R_pos
      (fun p=>((G.F Q).Z p∩U).card)
    let S:=(G.F Q).Z p∩U
    have hMaxR: (∑p∈(G.F Q).R,(((G.F Q).Z p∩U).card:ℝ))≤((G.F Q).R.card:ℝ)*S.card:=by
      exact_mod_cast hMax
    have hSize:(k:ℝ) ≤ 4*S.card:=by
      have hRPos:0 < ((G.F Q).R.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (G.F Q).R_pos
      apply (mul_le_mul_iff_of_pos_left hRPos).mp
      exact hQgood.trans (by nlinarith only [hMaxR])
    have hS:S.Nonempty:=Finset.card_pos.mp (by
      have hK:0 < (k:ℝ):=by exact_mod_cast hk
      have hPos:0 < (S.card:ℝ):=by linarith
      exact_mod_cast hPos)
    refine ⟨p,hp,S,Finset.inter_subset_left,hS,hSize,?_⟩
    intro T hT
    obtain ⟨hTZ,hTU⟩:=Finset.mem_inter.mp hT
    have hpP:p∈P:=(Finset.mem_filter.mp ((G.F Q).R_sub hp)).1
    have hTcell:coarseLabel n T=Q.val:=(Finset.mem_filter.mp ((G.F Q).Z_sub p hp hTZ)).2
    have hTglobal:T∈G.Z p:=by
      have he:=G.Z_cell Q p hpP
      rw[if_pos hp] at he
      exact (Finset.mem_filter.mp (he.symm ▸ hTZ)).1
    have hPFiber:p∈fiber P G.Z T:=by simp only [fiber,Finset.mem_filter];exact ⟨hpP,hTglobal⟩
    obtain ⟨q,hq,hAngle⟩:=hBroad T hTU p hPFiber
    have hq':q∈P∧T∈G.Z q:=by simpa only [fiber,Finset.mem_filter] using hq
    have hCell:T∈wwPhysicalCellRow n G.Z Q.val q:=Finset.mem_filter.mpr ⟨hq'.2,hTcell⟩
    have he:=G.Z_cell Q q hq'.1
    have hqR:q∈(G.F Q).R:=by
      by_contra! h
      rw[he,if_neg h] at hCell
      exact Finset.notMem_empty T hCell
    rw[he,if_pos hqR] at hCell
    exact ⟨q,hqR,hCell,by rw[abs_sub_comm];exact hAngle.le⟩

end
end R532.OS29
