module
public import R532.ActualWWGlobalTaggedFrame

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

def WWGlobalTaggedFrame.rows {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(I:Finset (WWBroadIndex G B))(p:GridPoint):Finset TubeLabel:=
    I.biUnion (fun i=>(H.F i).prep.R.liftRow p)

theorem WWGlobalTaggedFrame.lift_mem {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(i:WWBroadIndex G B){p:GridPoint}{T:TubeLabel}
    (hT:T∈(H.F i).prep.R.liftRow p):
    p∈P ∧ T∈G.Z p ∧ coarseLabel n T=i.1.val.val:=by
  have H':=((H.F i).prep.R.lift_char hT)
  have hP:p∈P:=(Finset.mem_filter.mp ((G.F i.1.val).R_sub H'.1)).1
  have hTZ:T∈(G.F i.1.val).Z p:=(H.F i).prep.R.lift_subset p hT
  have hEq:=G.Z_cell i.1.val p hP
  rw[if_pos H'.1] at hEq
  have hTT:T∈wwPhysicalCellRow n G.Z i.1.val.val p:=hEq.symm ▸ hTZ
  have hMem:T∈G.Z p∧coarseLabel n T=i.1.val.val:=Finset.mem_filter.mp hTT
  exact ⟨hP,hMem⟩

theorem WWGlobalTaggedFrame.rows_sub {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(I:Finset (WWBroadIndex G B))(p:GridPoint):
    H.rows I p⊆G.Z p:=by
  intro T hT;obtain ⟨i,hi,hT⟩:=Finset.mem_biUnion.mp hT;exact (H.lift_mem i hT).2.1

theorem WWGlobalTaggedFrame.rows_pairwise {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(p:GridPoint):
    (Set.univ:Set (WWBroadIndex G B)).PairwiseDisjoint (fun i=>(H.F i).prep.R.liftRow p):=by
  intro i hi j hj hij
  change Disjoint ((H.F i).prep.R.liftRow p) ((H.F j).prep.R.liftRow p)
  rcases i with ⟨Q,i⟩;rcases j with ⟨Q',j⟩
  by_cases h:Q=Q'
  · subst Q'
    have h' : i≠j:=fun he=>hij (by subst j;rfl)
    exact WWLocalLayerRefinement.lift_disjoint (H.F ⟨Q,i⟩).prep.R (H.F ⟨Q,j⟩).prep.R h' p
  · rw[Finset.disjoint_left]
    intro T hT hT'
    have h1:=H.lift_mem ⟨Q,i⟩ hT
    have h2:=H.lift_mem ⟨Q',j⟩ hT'
    exact h (Subtype.ext (Subtype.ext (h1.2.2.symm.trans h2.2.2)))

theorem WWGlobalTaggedFrame.rows_mass {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(I:Finset (WWBroadIndex G B)):
    (∑p∈P,((H.rows I p).card:ℝ))=∑i∈I,H.weight i:=by
  classical
  have hCard:∀p∈P,(H.rows I p).card=∑i∈I,((H.F i).prep.R.liftRow p).card:=fun p hp=>
    Finset.card_biUnion (fun i hi j hj hij=>H.rows_pairwise p (Set.mem_univ i) (Set.mem_univ j) hij)
  calc
    _=∑p∈P,∑i∈I,(((H.F i).prep.R.liftRow p).card:ℝ):=by
      apply Finset.sum_congr rfl
      intro p hp;rw[hCard p hp,Nat.cast_sum]
    _=∑i∈I,∑p∈P,(((H.F i).prep.R.liftRow p).card:ℝ):=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      let F:=G.F i.1.val
      let R:=(H.F i).prep.R
      have hF:F.R⊆P:=F.R_sub.trans (Finset.filter_subset _ _)
      have hMass:∑p∈F.R,(R.liftRow p).card=R.D.P.card*R.k':=
        R.lift_mass (fun p hp T hT=>(Finset.mem_filter.mp (F.Z_sub p hp hT)).2)
      have hZero:∀p∈P,p∉F.R→((R.liftRow p).card:ℝ)=0:=by
        intro p hp h
        have he:R.liftRow p=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun T hT=>h (R.lift_char hT).1)
        rw[he,Finset.card_empty,Nat.cast_zero]
      have he:∑p∈F.R,((R.liftRow p).card:ℝ)=∑p∈P,((R.liftRow p).card:ℝ):=
        Finset.sum_subset hF hZero
      change (∑p∈P,((R.liftRow p).card:ℝ))=(R.D.P.card:ℝ)*R.k'
      rw[←he]
      exact_mod_cast hMass

/-- The actual uniform carrier E of a refined layer contains only
fine physical labels from the corresponding original cell. -/
theorem WWGlobalTaggedFrame.carrier_sub {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(i:WWBroadIndex G B):
    (H.F i).prep.R.E⊆(wwPhysicalCellRow n (fun _=>P.biUnion Y) i.1.val.val (0,0)).image (wwPaddedTubeChart n w):=by
  intro v hv
  have hV: v∈((G.F i.1.val).D i.2).used:=(H.F i).prep.R.E_sub hv
  obtain ⟨a,ha,hva⟩:=Finset.mem_biUnion.mp hV
  rw[(G.F i.1.val).D_points i.2] at ha
  rw[(G.F i.1.val).D_rows i.2 a ha] at hva
  obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hva
  have hp: (G.F i.1.val).g a i.2∈(G.F i.1.val).R:=((G.F i.1.val).g_mem a ha i.2).1
  have hP: (G.F i.1.val).g a i.2∈P:=(Finset.mem_filter.mp ((G.F i.1.val).R_sub hp)).1
  obtain ⟨hTY,hTQ⟩:=Finset.mem_filter.mp ((G.F i.1.val).Z_sub _ hp hT)
  exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨_,hP,hTY⟩,hTQ⟩,rfl⟩

end
end R532.OS29
