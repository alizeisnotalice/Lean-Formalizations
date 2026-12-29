module
public import R532.ActualWWGlobalCellFrame
public import R532.ActualWWLocalHereditaryDichotomy

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Refined local layer still uses the identical actual physical
chart and actual fine shade support. The larger uniform carrier
for the hereditary C case stays inside the original chart shade. -/
structure WWLocalLayerRefinement {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C)(j:Fin F.μ)(B:ℝ) where
  k' : ℕ
  k_pos : 0<k'
  D : NiceConfig (n+w) s B ((C+2)*(2:ℝ)^w) k'
  E : Finset TubeLabel
  P_sub : D.P⊆F.Ls
  rows_sub : ∀p∈D.P,D.rows p⊆(F.D j).rows p
  D_used : D.U=D.used
  E_sub : E⊆(F.D j).used
  used_sub : D.used⊆E

def WWLocalLayerRefinement.liftRow {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j:Fin F.μ}(L:WWLocalLayerRefinement F j B)
    (p:GridPoint):Finset TubeLabel:=
  if p∈F.R ∧ wwPaddedPointChart l n w Q p∈L.D.P ∧ F.g (wwPaddedPointChart l n w Q p) j=p
  then (F.Z p).filter (fun T=>wwPaddedTubeChart n w T∈L.D.rows (wwPaddedPointChart l n w Q p))
  else ∅

theorem WWLocalLayerRefinement.lift_subset {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j:Fin F.μ}(L:WWLocalLayerRefinement F j B)(p:GridPoint):
    L.liftRow p⊆F.Z p:=by
  unfold WWLocalLayerRefinement.liftRow
  split
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

theorem WWLocalLayerRefinement.lift_char {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j:Fin F.μ}(L:WWLocalLayerRefinement F j B)
    {p:GridPoint}{T:TubeLabel}(hT:T∈L.liftRow p):
    p∈F.R ∧ wwPaddedPointChart l n w Q p∈L.D.P ∧ F.g (wwPaddedPointChart l n w Q p) j=p ∧
      wwPaddedTubeChart n w T∈L.D.rows (wwPaddedPointChart l n w Q p):=by
  unfold WWLocalLayerRefinement.liftRow at hT
  split at hT
  · rename_i h
    exact ⟨h.1,h.2.1,h.2.2,(Finset.mem_filter.mp hT).2⟩
  · exact (Finset.notMem_empty T hT).elim

theorem WWLocalLayerRefinement.lift_image {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j:Fin F.μ}(L:WWLocalLayerRefinement F j B)
    {a:GridPoint}(ha:a∈L.D.P):
    (L.liftRow (F.g a j)).image (wwPaddedTubeChart n w)=L.D.rows a:=by
  let p:=F.g a j
  have hG:=F.g_mem a (L.P_sub ha) j
  have hC:p∈F.R∧wwPaddedPointChart l n w Q p∈L.D.P∧F.g (wwPaddedPointChart l n w Q p) j=p:=by
    exact ⟨hG.1,hG.2.symm ▸ ha,by rw[hG.2]⟩
  change (L.liftRow p).image (wwPaddedTubeChart n w)=L.D.rows a
  unfold WWLocalLayerRefinement.liftRow
  rw[if_pos hC,hG.2]
  have hSub:L.D.rows a⊆(F.Z p).image (wwPaddedTubeChart n w):=by rw[←F.D_rows j a (L.P_sub ha)];exact L.rows_sub a ha
  ext T;constructor
  · intro hT
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
    exact (Finset.mem_filter.mp hU).2
  · intro hT
    obtain ⟨U,hU,he⟩:=Finset.mem_image.mp (hSub hT)
    exact Finset.mem_image.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,he.symm ▸ hT⟩,he⟩

theorem WWLocalLayerRefinement.lift_mass {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B:ℝ}
    {F:WWLocalCellFrame l n w N k Q P V s A C}{j:Fin F.μ}(L:WWLocalLayerRefinement F j B)
    (hQ:∀p∈F.R,∀T∈F.Z p,coarseLabel n T=Q):
    (∑p∈F.R,(L.liftRow p).card)=L.D.P.card*L.k':=by
  let g:=fun a=>F.g a j
  let R':=L.D.P.image g
  have hR':R'⊆F.R:=by
    intro p hp;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp;exact (F.g_mem a (L.P_sub ha) j).1
  have hGInj:Set.InjOn g (↑L.D.P:Set GridPoint):=by
    intro a ha b hb he
    have h1:wwPaddedPointChart l n w Q (g a)=a:=(F.g_mem a (L.P_sub ha) j).2
    have h2:wwPaddedPointChart l n w Q (g b)=b:=(F.g_mem b (L.P_sub hb) j).2
    rw[he,h2] at h1;exact h1.symm
  have hCard:∀a∈L.D.P,(L.liftRow (g a)).card=L.k':=by
    intro a ha
    have hp: g a∈F.R:=(F.g_mem a (L.P_sub ha) j).1
    have hInj:Set.InjOn (wwPaddedTubeChart n w) (↑(L.liftRow (g a)):Set TubeLabel):=fun T hT U hU he=>
      ww_paddedTube_inj n w (hQ _ hp T (L.lift_subset _ hT)) (hQ _ hp U (L.lift_subset _ hU)) he
    rw[←Finset.card_image_of_injOn hInj]
    rw[L.lift_image ha,L.D.row_card a ha]
  have hZero:∀p∈F.R,p∉R'→L.liftRow p=∅:=by
    intro p hp hp'
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T hT
    have H:=L.lift_char hT
    exact hp' (Finset.mem_image.mpr ⟨wwPaddedPointChart l n w Q p,H.2.1,H.2.2.1⟩)
  calc
    _=∑p∈R',(L.liftRow p).card:=by
      symm
      exact Finset.sum_subset hR' (fun p hp hp'=>by rw[hZero p hp hp',Finset.card_empty])
    _=∑a∈L.D.P,(L.liftRow (g a)).card:=Finset.sum_image hGInj
    _=_:=by rw[Finset.sum_const_nat hCard]

end
end R532.OS29
