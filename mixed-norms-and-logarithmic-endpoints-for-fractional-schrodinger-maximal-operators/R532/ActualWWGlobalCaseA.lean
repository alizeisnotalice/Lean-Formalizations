module
public import R532.ActualWWGlobalTaggedRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

theorem ww_global_cell_layer_count {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C μ:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C)
    (hBound:∀Q:TubeLabel,∀a:GridPoint,
      ((P.filter (fun p=>wwPhysicalPointChart l n Q p=a ∧ ∃T∈Y p,coarseLabel n T=Q)).card:ℝ)≤μ)
    (Q:wwPhysicalCells n P Y):((G.F Q).μ:ℝ)≤μ:=by
  let F:=G.F Q
  obtain ⟨a,ha⟩:=F.Ls_pos
  let R:=F.R.filter (fun p=>wwPaddedPointChart l n w Q.val p=a)
  have hR:R.card=F.μ:=F.fiber_card a ha
  obtain ⟨p,hp⟩:=Finset.card_pos.mp (by rw[hR];exact F.μ_pos)
  have hRsub:R⊆P.filter (fun q=>wwPhysicalPointChart l n Q.val q=wwPhysicalPointChart l n Q.val p ∧
      ∃T∈Y q,coarseLabel n T=Q.val):=by
    intro q hq
    obtain ⟨hqR,hqa⟩:=Finset.mem_filter.mp hq
    obtain ⟨hpR,hpa⟩:=Finset.mem_filter.mp hp
    have H':=Finset.mem_filter.mp (F.R_sub hqR)
    obtain ⟨T,hT⟩:=H'.2
    obtain ⟨hYT,hTQ⟩:=Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨H'.1,padLabel_injective (w-3) (hqa.trans hpa.symm),T,hYT,hTQ⟩
  calc
    _=(R.card:ℝ):=by rw[hR]
    _≤_:= (by exact_mod_cast Finset.card_le_card hRsub : (R.card:ℝ) ≤ ((P.filter (fun q=>wwPhysicalPointChart l n Q.val q=wwPhysicalPointChart l n Q.val p ∧
      ∃T∈Y q,coarseLabel n T=Q.val)).card:ℝ)).trans (hBound Q.val _)

theorem ww_actual_caseA_column {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t μ:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(hL:0≤L)(hμ:0≤μ)
    (hBound:∀Q:TubeLabel,∀a:GridPoint,
      ((P.filter (fun p=>wwPhysicalPointChart l n Q p=a ∧ ∃T∈Y p,coarseLabel n T=Q)).card:ℝ)≤μ)
    (I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=0)(T:TubeLabel):
    ((fiber P (H.rows I) T).card:ℝ)≤μ*L*(delta (n+w))^((s-t)/2):=by
  classical
  let R:=fiber P (H.rows I) T
  by_cases hR:R.Nonempty
  · obtain ⟨p,hp⟩:=hR
    have hp':p∈P∧T∈H.rows I p:=by simpa only [R,fiber,Finset.mem_filter] using hp
    obtain ⟨i,hi,hiT⟩:=Finset.mem_biUnion.mp hp'.2
    let Q:=i.1
    have hTQ:coarseLabel n T=Q.val.val:=(H.lift_mem i hiT).2.2
    let X:=fun j:Fin (G.F Q.val).μ=>P.filter (fun p=>⟨Q,j⟩∈I∧T∈(H.F ⟨Q,j⟩).prep.R.liftRow p)
    have hX:R⊆Finset.univ.biUnion X:=by
      intro q hq
      have hq':q∈P∧T∈H.rows I q:=by simpa only [R,fiber,Finset.mem_filter] using hq
      obtain ⟨j,hj,hjT⟩:=Finset.mem_biUnion.mp hq'.2
      have he: j.1=Q:=Subtype.ext (Subtype.ext ((H.lift_mem j hjT).2.2.symm.trans hTQ))
      rcases j with ⟨Q',j⟩
      change Q'=Q at he
      subst Q'
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hq'.1,hj,hjT⟩⟩
    have hSize:∀j:Fin (G.F Q.val).μ,((X j).card:ℝ) ≤ L*(delta (n+w))^((s-t)/2):=by
      intro j
      by_cases hj:⟨Q,j⟩∈I
      · let S:=(H.F ⟨Q,j⟩).prep.R
        let v:=wwPaddedTubeChart n w T
        let a:=wwPaddedPointChart l n w Q.val.val
        have hMap:∀p∈X j,a p∈fiber S.D.P S.D.rows v:=by
          intro p hp
          have H':=S.lift_char ((Finset.mem_filter.mp hp).2.2)
          simp only [fiber,Finset.mem_filter]
          exact ⟨H'.2.1,H'.2.2.2⟩
        have hInj:Set.InjOn a (↑(X j):Set GridPoint):=by
          intro p hp q hq he
          have Hp:=S.lift_char ((Finset.mem_filter.mp hp).2.2)
          have Hq:=S.lift_char ((Finset.mem_filter.mp hq).2.2)
          have hq' := Hq.2.2.1
          change (G.F Q.val).g (a q) j=q at hq'
          rw[←he] at hq'
          exact Hp.2.2.1.symm.trans hq'
        by_cases hNon:(X j).Nonempty
        · obtain ⟨p,hp⟩:=hNon
          have hp':a p∈S.D.P ∧ v∈S.D.rows (a p):=by simpa only [fiber,Finset.mem_filter] using hMap p hp
          exact (by exact_mod_cast Finset.card_le_card_of_injOn a hMap hInj : ((X j).card:ℝ)≤((fiber S.D.P S.D.rows v).card:ℝ)).trans
            ((H.F ⟨Q,j⟩).caseA (hI _ hj) v (Finset.mem_biUnion.mpr ⟨a p,hp'.1,hp'.2⟩))
        · rw[Finset.not_nonempty_iff_eq_empty.mp hNon,Finset.card_empty,Nat.cast_zero]
          exact mul_nonneg hL (Real.rpow_nonneg (delta_pos _).le _)
      · have he:X j=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun p hp=>hj (Finset.mem_filter.mp hp).2.1)
        rw[he,Finset.card_empty,Nat.cast_zero]
        exact mul_nonneg hL (Real.rpow_nonneg (delta_pos _).le _)
    calc
      _ ≤ ((Finset.univ.biUnion X).card:ℝ):=by exact_mod_cast Finset.card_le_card hX
      _ ≤ ∑j:Fin (G.F Q.val).μ,((X j).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑j:Fin (G.F Q.val).μ,L*(delta (n+w))^((s-t)/2):=Finset.sum_le_sum (fun j hj=>hSize j)
      _ ≤ _:=by
        simp[nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (ww_global_cell_layer_count G hBound Q.val)
          (mul_nonneg hL (Real.rpow_nonneg (delta_pos _).le _))).trans_eq (by ring)
  · change (R.card:ℝ)≤_
    rw[Finset.not_nonempty_iff_eq_empty.mp hR,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hμ hL) (Real.rpow_nonneg (delta_pos _).le _)

/-- Summed Case A has the true global incidence estimate: the
column cap is derived from actual local outcomes and the actual
near-parallel line multiplicity, not from a model of the rows. -/
theorem ww_actual_caseA_mass {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t μ:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(hL:0≤L)(hμ:0≤μ)
    (hBound:∀Q:TubeLabel,∀a:GridPoint,
      ((P.filter (fun p=>wwPhysicalPointChart l n Q p=a ∧ ∃T∈Y p,coarseLabel n T=Q)).card:ℝ)≤μ)
    (I:Finset (WWBroadIndex G B))(hI:∀i∈I,(H.F i).tag=0):
    ∑i∈I,H.weight i ≤ μ*L*(delta (n+w))^((s-t)/2)*((P.biUnion Y).card:ℝ):=by
  rw[←H.rows_mass I]
  have he:(∑p∈P,((H.rows I p).card:ℝ))=∑T∈P.biUnion (H.rows I),((fiber P (H.rows I) T).card:ℝ):=by
    exact (fiber_card_sum P (P.biUnion (H.rows I)) (H.rows I) (fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩)).symm
  rw[he]
  calc
    _≤∑T∈P.biUnion (H.rows I),μ*L*(delta (n+w))^((s-t)/2):=
      Finset.sum_le_sum (fun T hT=>ww_actual_caseA_column H hL hμ hBound I hI T)
    _≤_:=by
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hSub:P.biUnion (H.rows I)⊆P.biUnion Y:=by
        intro T hT;obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
        exact Finset.mem_biUnion.mpr ⟨p,hp,G.Z_sub p hp (H.rows_sub I p hT)⟩
      have hh:( (P.biUnion (H.rows I)).card:ℝ)≤((P.biUnion Y).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      exact (mul_le_mul_of_nonneg_right hh (mul_nonneg (mul_nonneg hμ hL) (Real.rpow_nonneg (delta_pos _).le _))).trans_eq (by ring)

end
end R532.OS29
