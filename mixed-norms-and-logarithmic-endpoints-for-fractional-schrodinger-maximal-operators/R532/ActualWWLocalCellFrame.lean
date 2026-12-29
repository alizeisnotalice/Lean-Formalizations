module
public import R532.ActualWWUniformChartFibers
public import R532.ActualWWLocalShadeProjection

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Actual local physical-cell packet family. Every chart label
has exactly mu original lines, genuinely enumerated. The rows
are literal images of the retained fine physical shades of those
lines, so later local dichotomy and coarse transfer apply to
the same physical mass. -/
structure WWLocalCellFrame (l n w N k:ℕ)(Q:TubeLabel)(P:Finset GridPoint)(V:GridPoint→Finset TubeLabel)
    (s A C:ℝ) where
  R : Finset GridPoint
  R_pos : R.Nonempty
  R_sub : R⊆P
  μ : ℕ
  μ_pos : 0 < μ
  Ls : Finset GridPoint
  Ls_eq : Ls=R.image (wwPaddedPointChart l n w Q)
  Ls_pos : Ls.Nonempty
  Ls_uniform : ∀j≤N,branchUniformAt Ls (w*j)
  fiber_card : ∀a∈Ls,(R.filter (fun p=>wwPaddedPointChart l n w Q p=a)).card=μ
  g : GridPoint→Fin μ→GridPoint
  g_mem : ∀a∈Ls,∀j,g a j∈R∧wwPaddedPointChart l n w Q (g a j)=a
  g_inj : ∀a∈Ls,Function.Injective (g a)
  g_surj : ∀p∈R,∃j,g (wwPaddedPointChart l n w Q p) j=p
  Z : GridPoint→Finset TubeLabel
  Z_sub : ∀p∈R,Z p⊆V p
  Z_card : ∀p∈R,(Z p).card=k
  D : Fin μ→NiceConfig (n+w) s A ((C+2)*(2:ℝ)^w) k
  D_points : ∀j,(D j).P=Ls
  D_used : ∀j,(D j).U=(D j).used
  D_rows : ∀j,∀a∈Ls,(D j).rows a=(Z (g a j)).image (wwPaddedTubeChart n w)

theorem ww_actual_local_cell_frame (l n w N k:ℕ)(hw:3 ≤ w)(hk:0 < k)
    (Q:TubeLabel)(P:Finset GridPoint)(V:GridPoint→Finset TubeLabel){s A C:ℝ}(hC:0 ≤ C)
    (hP:P.Nonempty)(hBox:∀p∈P,inBox (l+n) p)(hCscale:C*delta n ≤ 1)
    (hSize:∀p∈P,k ≤ (V p).card)
    (hI:∀p∈P,∀T∈V p,coarseLabel n T=Q ∧ incidence (delta (l+n)) C p T)
    (hNC:∀p∈P,∀S⊆V p,S.card=k → slopeNC (delta (n+w)) s A (S.image (wwPaddedTubeChart n w))):
    ∃F:WWLocalCellFrame l n w N k Q P V s A C,
      P.card≤2*(Nat.log 2 P.card+1)*(2*(2*w+1))^N*F.R.card:=by
  let f:=wwPaddedPointChart l n w Q
  let v:=wwPaddedTubeChart n w
  obtain ⟨R,hR,hRpos,μ,hμ,Ls,hLs,hLspos,hLsUni,hLoss,hFib,g,hG,hGInj,hGSurj⟩:=
    ww_actual_uniform_chart_fibers w N P hP f
  let Z:=fun p:GridPoint=>if hp:p∈R then (Finset.exists_subset_card_eq (hSize p (hR hp))).choose else ∅
  have hZ:∀p∈R,Z p⊆V p ∧ (Z p).card=k:=by
    intro p hp;dsimp[Z];rw[dif_pos hp];exact (Finset.exists_subset_card_eq (hSize p (hR hp))).choose_spec
  have hLBox:∀a∈Ls,inBox (n+w) a:=by
    intro a ha
    rw[hLs] at ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    have hVPos:(V p).Nonempty:=Finset.card_pos.mp (hk.trans_le (hSize p (hR hp)))
    obtain ⟨T,hT⟩:=hVPos
    exact ww_paddedPoint_box l n w hw Q T p (hI p (hR hp) T hT).1 hCscale (hBox p (hR hp)) (hI p (hR hp) T hT).2
  let W:=fun j:Fin μ=>fun a:GridPoint=>(Z (g a j)).image v
  have hW:∀j:Fin μ,∀a∈Ls,(W j a).card=k:=by
    intro j a ha
    have hp: g a j∈R:=(hG a ha j).1
    rw[show W j a=(Z (g a j)).image v by rfl,Finset.card_image_of_injOn]
    · exact (hZ _ hp).2
    · intro T hT S hS he
      exact ww_paddedTube_inj n w (hI _ (hR hp) T ((hZ _ hp).1 hT)).1
        (hI _ (hR hp) S ((hZ _ hp).1 hS)).1 he
  let D':Fin μ→NiceConfig (n+w) s A ((C+2)*(2:ℝ)^w) k:=fun j=>
    {P:=Ls,U:=Ls.biUnion (W j),rows:=W j,P_pos:=hLspos,P_box:=hLBox,
     row_sub:=fun a ha T hT=>Finset.mem_biUnion.mpr ⟨a,ha,hT⟩,
     row_card:=hW j,
     row_nc:=fun a ha=>hNC _ (hR (hG a ha j).1) _ (hZ _ (hG a ha j).1).1 (hZ _ (hG a ha j).1).2,
     row_inc:=by
       intro a ha T hT
       obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
       have hp:=hG a ha j
       have H':=hI _ (hR hp.1) U ((hZ _ hp.1).1 hU)
       have hInc:=ww_padded_incidence l n w hw Q U (g a j) H'.1 hC H'.2
       change incidence (delta (n+w)) ((C+2)*(2:ℝ)^w) (f (g a j)) (v U) at hInc
       rw[hp.2] at hInc
       exact ⟨hInc,by
         have hB:=box_coordinates (ww_paddedTube_box n w hw U)
         rw[abs_of_nonneg hB.1];exact hB.2.1.le⟩}
  let F:WWLocalCellFrame l n w N k Q P V s A C:=
    {R:=R,R_pos:=hRpos,R_sub:=hR,μ:=μ,μ_pos:=hμ,Ls:=Ls,Ls_eq:=hLs,Ls_pos:=hLspos,Ls_uniform:=hLsUni,
     fiber_card:=hFib,g:=g,g_mem:=hG,g_inj:=hGInj,g_surj:=hGSurj,Z:=Z,Z_sub:=fun p hp=>(hZ p hp).1,
     Z_card:=fun p hp=>(hZ p hp).2,D:=D',D_points:=fun j=>rfl,D_used:=fun j=>rfl,D_rows:=fun j a ha=>rfl}
  exact ⟨F,hLoss⟩

theorem WWLocalCellFrame.card_mul {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C):
    F.R.card=F.Ls.card*F.μ:=by
  rw[Finset.card_eq_sum_card_image (wwPaddedPointChart l n w Q) F.R,←F.Ls_eq]
  exact Finset.sum_const_nat F.fiber_card

end
end R532.OS29
