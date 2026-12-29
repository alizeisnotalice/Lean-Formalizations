module
public import R532.ActualWWLocalCellFrame

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

/-- Every original retained line appears in exactly its true
chart segment-layer and has the same actual geometric row and
relative slope condition. -/
theorem WWLocalCellFrame.row_data {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C){p:GridPoint}(hp:p∈F.R):
    let a:=wwPaddedPointChart l n w Q p
    let U:=(F.Z p).image (wwPaddedTubeChart n w)
    a∈F.Ls ∧ slopeNC (delta (n+w)) s A U ∧
      ∀T∈U,incidence (delta (n+w)) ((C+2)*(2:ℝ)^w) a T ∧ |gridX (delta (n+w)) T| ≤ 1:=by
  intro a U
  have ha:a∈F.Ls:=by rw[F.Ls_eq];exact Finset.mem_image_of_mem _ hp
  obtain ⟨j,hj⟩:=F.g_surj p hp
  have hP:a∈(F.D j).P:=by rw[F.D_points j];exact ha
  have hRow:(F.D j).rows a=U:=by rw[F.D_rows j a ha];change F.g (wwPaddedPointChart l n w Q p) j=p at hj;rw[hj]
  refine ⟨ha,?_,?_⟩
  · rw[←hRow];exact (F.D j).row_nc a hP
  · rw[←hRow]
    exact (F.D j).row_inc a hP

/-- Broad physical fine shades yield the genuine local lower-cover
hypothesis on the SAME uniform local chart family, simultaneously
at every coarser scale. The broad partner may be a different
layer; its actual chart label still lies in the common Ls. -/
theorem ww_actual_local_cell_broad_cover {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C B α:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C)
    (hw:3 ≤ w)(hC:0 ≤ C)(hs:0 ≤ s)(hA:0 < A)(hB:1 ≤ B)(hα:0 < α)(hα1:α ≤ 1)
    (hαsep:16*delta (n+3) ≤ α)
    (hQ:∀p∈F.R,∀T∈F.Z p,coarseLabel n T=Q)
    (p:GridPoint)(hp:p∈F.R)(S:Finset TubeLabel)(hS:S.Nonempty)(hSub:S⊆F.Z p)
    (hMass:(k:ℝ) ≤ B*S.card)
    (hPartner:∀T∈S,∃q∈F.R,T∈F.Z q∧α ≤ |gridY (delta (l+n)) q-gridY (delta (l+n)) p|):
    ∀a b:ℕ,n+w=a+b →
      1 ≤ ((F.Ls.image (coarseLabel b)).card:ℝ)*(A*B)*
        ((2+4*((C+2)*(2:ℝ)^w))*delta a/(α/16))^s:=by
  intro a b he
  let f:=wwPaddedTubeChart n w
  let g:=wwPaddedPointChart l n w Q
  let U:=S.image f
  let U₀:=(F.Z p).image f
  have hd:0 < delta (a+b):=delta_pos _
  have hP:=F.row_data hp
  have hSImg:U⊆U₀:=Finset.image_subset_image hSub
  have hSCard:U.card=S.card:=Finset.card_image_of_injOn (fun T hT U hU he=>ww_paddedTube_inj n w
    (hQ p hp T (hSub hT)) (hQ p hp U (hSub hU)) he)
  have hSCard₀:U₀.card=k:=by
    rw[Finset.card_image_of_injOn]
    · exact F.Z_card p hp
    · intro T hT U hU he
      exact ww_paddedTube_inj n w (hQ p hp T hT) (hQ p hp U hU) he
  have hRet:(U₀.card:ℝ) ≤ B*U.card:=by rw[hSCard₀,hSCard];exact hMass
  have hNC:slopeNC (delta (a+b)) s (A*B) U:=by
    rw[←he]
    exact slopeNC_subset hSImg hA.le (fun r hr=>(delta_pos _).le.trans hr) hRet hP.2.1
  have hInc:∀T∈U,incidence (delta (a+b)) ((C+2)*(2:ℝ)^w) (g p) T∧|gridX (delta (a+b)) T| ≤ 1:=by
    intro T hT;rw[←he];exact hP.2.2 T (hSImg hT)
  have hPart:∀T∈U,∃q∈F.Ls,incidence (delta (a+b)) ((C+2)*(2:ℝ)^w) q T∧
      α/16 ≤ |gridY (delta (a+b)) q-gridY (delta (a+b)) (g p)|:=by
    intro T hT
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨q,hq,hQU,hSep⟩:=hPartner U hU
    have H':=F.row_data hq
    refine ⟨g q,H'.1,?_,?_⟩
    · rw[←he]
      exact (H'.2.2 _ (Finset.mem_image_of_mem _ hQU)).1
    · rw[←he]
      exact ww_padded_broad_angle l n w hw Q q p hαsep hSep
  exact ww_actual_grid_broad_cover a b (show 0 ≤ (C+2)*(2:ℝ)^w by positivity)
    (by positivity : 0 < α/16) (by linarith : α/16 ≤ 1) hs (mul_pos hA (zero_lt_one.trans_le hB))
    F.Ls (g p) U (hS.image _) hInc hPart hNC

end
end R532.OS29
