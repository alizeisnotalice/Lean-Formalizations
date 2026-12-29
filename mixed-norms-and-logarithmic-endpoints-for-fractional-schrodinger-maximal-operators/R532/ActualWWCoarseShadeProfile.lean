module
public import R532.ActualWWCoarseShadeRepresentatives

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

theorem ww_grid_shade_coarse_index {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){i:ℕ}(hi:i∈H.S p){b:ℕ}(hb:b ≤ N):
    (coarseLabel (m*(N-b)) (H.F p i)).1=H.q p*gridBase (m*b)+(i/(2^m)^(N-b):ℕ):=by
  have he:m*N=m*b+m*(N-b):=by rw[←Nat.mul_add];congr;omega
  have hB:=gridBase_pos (m*(N-b))
  unfold coarseLabel
  simp only
  rw[H.F_slope p hp i hi]
  conv_lhs=>rw[he,gridBase_add,←mul_assoc,Int.mul_add_ediv_right _ _ hB.ne']
  congr 1
  have hK:gridBase (m*(N-b))=(((2^m)^(N-b):ℕ):ℤ):=by
    unfold gridBase
    push_cast
    rw[pow_mul]
  rw[hK,Int.natCast_ediv]

theorem ww_grid_shade_index_coordinate {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){i:ℕ}(hi:i∈H.S p){b:ℕ}(hb:b ≤ N):
    gridX (delta (m*b)) (coarseLabel (m*(N-b)) (H.F p i))=
      (H.q p:ℝ)+delta (m*b)*(i/(2^m)^(N-b):ℕ):=by
  unfold gridX
  rw[ww_grid_shade_coarse_index H hp hi hb,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  rw[mul_add,show delta (m*b)*((H.q p:ℝ)*(gridBase (m*b):ℝ))=(H.q p:ℝ)*(delta (m*b)*(gridBase (m*b):ℝ)) by ring,
    delta_mul_base,mul_one]

/-- The actual coarse-image label slopes coincide exactly with the
selected reference tree's occupied parent intervals, both for
ordinary physical coarsening and anisotropic line-group chart.
Each original coarse slope block contains precisely the same
number of fine leaves. -/
theorem ww_actual_coarse_shade_profile {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N)(f:TubeLabel→TubeLabel)
    (hf:∀T∈H.rows p,(f T).1=(coarseLabel (m*(N-b)) T).1):
    let U:=wwNodeSet (2^m) (H.S p) (N-b)
    ((H.rows p).image f).image Prod.fst=U.image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ)) ∧
    ∀T∈(H.rows p).image f,
      ((H.rows p).filter (fun V=>(f V).1=T.1)).card=wwLeafProduct H.g (N-b):=by
  intro U
  let L:=fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ)
  have hL:Function.Injective L:=by intro i j he;dsimp[L] at he;omega
  have hSlope:∀i∈H.S p,(f (H.F p i)).1=L (i/(2^m)^(N-b)):=by
    intro i hi
    rw[hf _ (Finset.mem_image_of_mem _ hi),ww_grid_shade_coarse_index H hp hi hb]
  have hImage:((H.rows p).image f).image Prod.fst=U.image L:=by
    ext a;constructor
    · intro ha
      obtain ⟨T,hT,he⟩:=Finset.mem_image.mp ha
      obtain ⟨V,hV,rfl⟩:=Finset.mem_image.mp hT
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hV
      rw[←he,hSlope i hi]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi)
    · intro ha
      obtain ⟨j,hj,he⟩:=Finset.mem_image.mp ha
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact Finset.mem_image.mpr ⟨f (H.F p i),Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hi),
        (hSlope i hi).trans he⟩
  refine ⟨hImage,?_⟩
  intro T hT
  have hT':T.1∈U.image L:=by rw[←hImage];exact Finset.mem_image_of_mem _ hT
  obtain ⟨j,hj,hj'⟩:=Finset.mem_image.mp hT'
  let R:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=j)
  have hR:((H.rows p).filter (fun V=>(f V).1=T.1))=R.image (H.F p):=by
    ext V;constructor
    · intro hV
      obtain ⟨hV,hV'⟩:=Finset.mem_filter.mp hV
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hV
      rw[hSlope i hi,←hj'] at hV'
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,hL hV'⟩)
    · intro hV
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hV
      obtain ⟨hi,hi'⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,by rw[hSlope i hi,hi',hj']⟩
  rw[hR,Finset.card_image_of_injOn (fun i hi j' hj' he=>ww_grid_shade_inj H hp
    (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj').1 he)]
  exact wwProfileLeafCard (H.S_profile p hp) _ (Nat.sub_le _ _) j hj

/-- Extract true representatives of each coarse horizontal parent
with a comparable amount of the original fine shade. Their exact
cardinality is the coarse branch count. -/
theorem ww_actual_coarse_profile_representatives {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N)
    {C':ℝ}(hC':0 ≤ C')(p':GridPoint)(f:TubeLabel→TubeLabel)
    (hf:∀T∈H.rows p,(f T).1=(coarseLabel (m*(N-b)) T).1)
    (hI:∀T∈H.rows p,incidence (delta (m*b)) C' p' (f T)):
    ∃W⊆(H.rows p).image f,W.Nonempty ∧
      W.card=(wwNodeSet (2^m) (H.S p) (N-b)).card ∧ Set.InjOn Prod.fst (↑W:Set TubeLabel) ∧
      W.image Prod.fst=(wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ)) ∧
      ∀T∈W,(wwLeafProduct H.g (N-b):ℝ) ≤ (2*C'+1)*(((H.rows p).filter (fun U=>f U=T)).card:ℝ):=by
  have hV:(H.rows p).Nonempty:=(H.S_pos p hp).image _
  obtain ⟨W,hW,hWpos,hProj,hCard,hInj,hFib⟩:=ww_actual_coarse_shade_representatives (delta_pos (m*b)) hC' p' (H.rows p) f hV hI
  obtain ⟨hS,hF⟩:=ww_actual_coarse_shade_profile H hp hb f hf
  rw[hS] at hProj hCard
  have hP:((wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ))).card=
      (wwNodeSet (2^m) (H.S p) (N-b)).card:=Finset.card_image_of_injOn (fun i hi j hj he=>by omega)
  rw[hP] at hCard
  refine ⟨W,hW,hWpos,hCard,hInj,hProj,?_⟩
  intro T hT
  rw[←hF T (hW hT)]
  exact hFib T hT

end
end R532.OS29
