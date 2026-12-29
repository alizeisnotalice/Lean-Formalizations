module
public import R532.ActualWWGridShadeScale

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Pick one actual coarse label per occupied horizontal block
whose genuine fine preimage has the largest cardinality. Every
occupied horizontal block is retained, hence the common shade
profile is not silently changed. Bounds account for original
intercept multiplicity. -/
theorem ww_actual_coarse_shade_representatives {d C:ℝ}(hd:0 < d)(hC:0 ≤ C)
    (p:GridPoint)(V:Finset TubeLabel)(f:TubeLabel→TubeLabel)(hV:V.Nonempty)
    (hInc:∀T∈V,incidence d C p (f T)):
    ∃W⊆V.image f,W.Nonempty ∧ W.image Prod.fst=(V.image f).image Prod.fst ∧
      W.card=((V.image f).image Prod.fst).card ∧ Set.InjOn Prod.fst (↑W:Set TubeLabel)∧
      ∀T∈W,((V.filter (fun U=>(f U).1=T.1)).card:ℝ) ≤
        (2*C+1)*((V.filter (fun U=>f U=T)).card:ℝ):=by
  classical
  let Z:=V.image f
  let A:=Z.image Prod.fst
  let Zₐ:=fun a:ℤ=>Z.filter (fun T=>T.1=a)
  let w:=fun T:TubeLabel=>(V.filter (fun U=>f U=T)).card
  have hZ:∀a∈A,(Zₐ a).Nonempty:=by
    intro a ha;obtain ⟨T,hT,he⟩:=Finset.mem_image.mp ha
    exact ⟨T,Finset.mem_filter.mpr ⟨hT,he⟩⟩
  have hCount:∀a∈A,((Zₐ a).card:ℝ) ≤ 2*C+1:=by
    intro a ha
    exact tube_intercept_count hd hC p a Z (by
      intro T hT
      obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
      exact hInc U hU)
  let g:=fun a:ℤ=>if ha:a∈A then (ww_weighted_pigeonhole (Zₐ a) (hZ a ha) w).choose else 0
  have hg:∀a∈A,g a∈Zₐ a∧(∑T∈Zₐ a,w T) ≤ (Zₐ a).card*w (g a):=by
    intro a ha;dsimp[g];rw[dif_pos ha]
    exact (ww_weighted_pigeonhole (Zₐ a) (hZ a ha) w).choose_spec
  let W:=A.image g
  have hWsub:W⊆Z:=by
    intro T hT
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
    exact (Finset.mem_filter.mp (hg a ha).1).1
  have hWproj:W.image Prod.fst=A:=by
    ext a;constructor
    · intro ha
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hT
      rwa[(Finset.mem_filter.mp (hg b hb).1).2]
    · intro ha
      exact Finset.mem_image.mpr ⟨g a,Finset.mem_image_of_mem _ ha,(Finset.mem_filter.mp (hg a ha).1).2⟩
  have hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel):=by
    intro T hT S hS he
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hS
    change (g a).1=(g b).1 at he
    rw[(Finset.mem_filter.mp (hg a ha).1).2,(Finset.mem_filter.mp (hg b hb).1).2] at he
    rw[he]
  refine ⟨W,hWsub,(hV.image f |>.image Prod.fst).image g,hWproj,?_,hInj,?_⟩
  · change W.card=A.card; rw[←hWproj,Finset.card_image_of_injOn hInj]
  · intro T hT
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT
    have haEq:(g a).1=a:=(Finset.mem_filter.mp (hg a ha).1).2
    rw[haEq]
    let S:=V.filter (fun U=>(f U).1=a)
    have hImg:S.image f=Zₐ a:=by
      ext T;constructor
      · intro hT
        obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
        obtain ⟨hU1,hU2⟩:=Finset.mem_filter.mp hU
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hU1,hU2⟩
      · intro hT
        obtain ⟨hT1,hT2⟩:=Finset.mem_filter.mp hT
        obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT1
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hU,hT2⟩)
    have hFib:∀T∈Zₐ a,(S.filter (fun U=>f U=T)).card=w T:=by
      intro T hT
      have ht: T.1=a:=(Finset.mem_filter.mp hT).2
      congr 1
      ext U; simp only [S,w,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hU,he⟩
        exact ⟨⟨hU,he ▸ ht⟩,he⟩
    have hSum:S.card=∑T∈Zₐ a,w T:=by
      rw[Finset.card_eq_sum_card_image f S,hImg];exact Finset.sum_congr rfl hFib
    have H:(S.card:ℝ) ≤ ((Zₐ a).card:ℝ)*(w (g a):ℝ):=by
      rw[hSum]; exact_mod_cast (hg a ha).2
    exact H.trans (mul_le_mul_of_nonneg_right (hCount a ha) (Nat.cast_nonneg _))

end
end R532.OS29
