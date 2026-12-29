module
public import R532.ActualWWGlobalLayerDichotomy

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- The actual disjoint layer-index dictionary in a fixed broad
physical cell family. -/
abbrev WWBroadIndex {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C)(B:Finset (wwPhysicalCells n P Y)) :=
    Σ Q:B,Fin (G.F Q.val).μ

/-- Each retained physical layer is tagged by the genuine local
dichotomy; its mass is the actual refined row incidence count. -/
structure WWGlobalTaggedFrame {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (G:WWGlobalCellFrame l n w N k P Y s A C)(B:Finset (wwPhysicalCells n P Y))(η L ν c t:ℝ) where
  F : ∀i:WWBroadIndex G B,WWLocalLayerTagged (G.F i.1.val) i.2 η L ν c t

abbrev WWGlobalTaggedFrame.weight {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(i:WWBroadIndex G B):ℝ:=
    ((H.F i).prep.R.D.P.card:ℝ)*(H.F i).prep.R.k'

theorem ww_actual_weighted_three_tags {ι:Type*}[DecidableEq ι](I:Finset ι)(tag:ι→Fin 3)(f:ι→ℝ):
    ∃b:Fin 3,(∑i∈I,f i)/3 ≤ ∑i∈I.filter (fun i=>tag i=b),f i:=by
  classical
  have he:(∑b:Fin 3,∑i∈I.filter (fun i=>tag i=b),f i)=∑i∈I,f i:=
    Finset.sum_fiberwise_of_maps_to (fun i hi=>Finset.mem_univ (tag i)) f
  by_contra! h
  have hh:∑b:Fin 3,∑i∈I.filter (fun i=>tag i=b),f i < ∑b:Fin 3,(∑i∈I,f i)/3:=by
    apply Finset.sum_lt_sum
    · intro b hb;exact (h b).le
    · exact ⟨0,Finset.mem_univ _,h 0⟩
  rw[he] at hh
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  linarith

theorem ww_actual_tagged_mass {l n w N k:ℕ}{P:Finset GridPoint}{Y:GridPoint→Finset TubeLabel}{s A C η L ν c t:ℝ}
    {G:WWGlobalCellFrame l n w N k P Y s A C}{B:Finset (wwPhysicalCells n P Y)}
    (H:WWGlobalTaggedFrame G B η L ν c t)(hL:0≤L)
    (hB:(∑p∈P,((G.Z p).card:ℝ))/4 ≤ ∑Q∈B,(((G.F Q).R.card:ℝ)*k)):
    ∃b:Fin 3,(∑p∈P,((G.Z p).card:ℝ)) ≤
        12*L*∑i∈(Finset.univ : Finset (WWBroadIndex G B)).filter (fun i=>(H.F i).tag=b),H.weight i:=by
  classical
  have hh:(∑Q∈B,(((G.F Q).R.card:ℝ)*k)) ≤ L*∑i:WWBroadIndex G B,H.weight i:=by
    rw[←Finset.sum_attach B (fun Q=>((G.F Q).R.card:ℝ)*k)]
    change (∑Q:B,((G.F Q.val).R.card:ℝ)*k) ≤ _
    have he: (∑i:WWBroadIndex G B,H.weight i)=∑Q:B,∑j:Fin (G.F Q.val).μ,H.weight ⟨Q,j⟩:=by
      exact Fintype.sum_sigma' (fun Q j=>H.weight ⟨Q,j⟩)
    rw[he,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Q hQ
    rw[(G.F Q.val).card_mul,Nat.cast_mul]
    have hE:((G.F Q.val).Ls.card:ℝ)*((G.F Q.val).μ:ℝ)*k=
        ∑j:Fin (G.F Q.val).μ,((G.F Q.val).Ls.card:ℝ)*k:=by
      simp[nsmul_eq_mul];ring
    rw[hE,Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>by simpa only [WWGlobalTaggedFrame.weight,mul_assoc] using (H.F ⟨Q,j⟩).prep.mass)
  obtain ⟨b,hb⟩:=ww_actual_weighted_three_tags (Finset.univ : Finset (WWBroadIndex G B)) (fun i=>(H.F i).tag) H.weight
  refine ⟨b,?_⟩
  have hm:=mul_le_mul_of_nonneg_left hb hL
  nlinarith only [hB,hh,hm]

/-- A layer selects original physical incidences, and the very
same original point can belong to only one selected layer in
each physical cell. -/
theorem WWLocalLayerRefinement.lift_disjoint {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B₁ B₂:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j j':Fin F.μ}(L:WWLocalLayerRefinement F j B₁)(L':WWLocalLayerRefinement F j' B₂)
    (hjj':j≠j')(p:GridPoint):Disjoint (L.liftRow p) (L'.liftRow p):=by
  rw[Finset.disjoint_left]
  intro T hT hT'
  have H:=L.lift_char hT
  have H':=L'.lift_char hT'
  exact hjj' (F.g_inj (wwPaddedPointChart l n w Q p) (L.P_sub H.2.1) (H.2.2.1.trans H'.2.2.1.symm))

end
end R532.OS29
