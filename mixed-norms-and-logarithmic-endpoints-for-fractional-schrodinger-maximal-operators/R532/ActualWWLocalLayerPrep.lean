module
public import R532.ActualWWGlobalBroadCells

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Uniform local layer ready for the actual hereditary 3.10
dichotomy. All its numerical assumptions are obtained from true
original row counts, the actual refinement and the original
common broad cover (with explicit finite losses). -/
structure WWLocalLayerPrepared {l n w N k:ℕ}{Q:TubeLabel}{P:Finset GridPoint}{V:GridPoint→Finset TubeLabel}{s A C:ℝ}
    (F:WWLocalCellFrame l n w N k Q P V s A C)(j:Fin F.μ)(η L:ℝ) where
  R : WWLocalLayerRefinement F j ((delta (n+w))^(-η))
  mass : (F.Ls.card:ℝ)*k ≤ L*(R.D.P.card:ℝ)*R.k'
  P_uniform : ∀j≤N,branchUniformAt R.D.P (w*j)
  E_uniform : ∀j≤N,branchUniformAt R.E (w*j)
  row_uniform : ∀p∈R.D.P,∀j≤N,branchUniformAt (R.D.rows p) (w*j)
  P_cover : ∀j≤N,(delta (w*j))^(-s)*(delta (n+w))^η ≤ ((R.D.P.image (coarseLabel (n+w-w*j))).card:ℝ)
  k_low : (delta (n+w))^(-s+η) ≤ (R.k':ℝ)
  k_high : (R.k':ℝ) ≤ (delta (n+w))^(-s-η)
  mul_bound : ∀v∈R.D.used,((fiber R.D.P R.D.rows v).card:ℝ) ≤ L*(R.k':ℝ)*R.D.P.card/R.D.U.card

theorem ww_actual_local_layer_prep {ξ:ℝ}(hξ:0<ξ):
    ∃w₀:ℕ,∀w≥w₀,∀l n N k:ℕ,n+w=w*N→0<k →
    ∀(Q:TubeLabel)(P:Finset GridPoint)(V:GridPoint→Finset TubeLabel)(s A C η L:ℝ),
      0≤A → 0≤L →
      ∀F:WWLocalCellFrame l n w N k Q P V s A C,
      wwLocalRefinementLoss w N ξ F.Ls≤L → A*L ≤ (delta (n+w))^(-η) →
      L*(delta (n+w))^(-s+η) ≤ (k:ℝ) → (k:ℝ) ≤ (delta (n+w))^(-s-η) →
      (∀u≤N,L*((delta (w*u))^(-s)*(delta (n+w))^η) ≤ ((F.Ls.image (coarseLabel (n+w-w*u))).card:ℝ)) →
      (∀p∈F.R,∀T∈F.Z p,inBox (n+w) (wwPaddedTubeChart n w T)) →
      ∀j:Fin F.μ,Nonempty (WWLocalLayerPrepared F j η L):=by
  obtain ⟨w₀,HU⟩:=ww_actual_local_uniform_refinement hξ
  refine ⟨w₀,?_⟩
  intro w hw l n N k hTot hk Q P V s A C η L hA hL F hRef hCoeff hkLow hkHigh hCover hTbox j
  let D:NiceConfig (w*N) s A ((C+2)*(2:ℝ)^w) k:=hTot ▸ (F.D j)
  have hDP:D.P=F.Ls:=(ww_castNice_fields hTot (F.D j)).1.trans (F.D_points j)
  have hDR:D.rows=(F.D j).rows:=(ww_castNice_fields hTot (F.D j)).2.1
  have hDU:D.used=(F.D j).used:=(ww_castNice_fields hTot (F.D j)).2.2
  have hBox:∀T∈D.used,inBox (w*N) T:=by
    intro T hT;rw[hDU] at hT
    obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    rw[F.D_points j] at hp
    rw[F.D_rows j p hp] at hT
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp hT
    rw[←hTot]
    exact hTbox (F.g p j) (F.g_mem p hp j).1 U hU
  obtain ⟨k',hk',D₁,E,hDP₁,hRows,hUsed,hE,hES,hPU,hEU,hRU,hMass,hMret,hPret,hMult⟩:=HU w hw N k hk s A ((C+2)*(2:ℝ)^w) hA D hBox
  have hLoss:wwLocalRefinementLoss w N ξ D.P≤L:=by rwa[hDP]
  have hCoeff':A*wwLocalRefinementLoss w N ξ D.P≤(delta (w*N))^(-η):=
    (mul_le_mul_of_nonneg_left hLoss hA).trans (by rwa[←hTot])
  let D₂:=D₁.enlarge hCoeff'
  let D₃:NiceConfig (n+w) s ((delta (n+w))^(-η)) ((C+2)*(2:ℝ)^w) k':=
    {P:=D₂.P,U:=D₂.U,rows:=D₂.rows,P_pos:=D₂.P_pos,
     P_box:=by rw[hTot];exact D₂.P_box,
     row_sub:=D₂.row_sub,row_card:=D₂.row_card,
     row_nc:=by rw[hTot];exact D₂.row_nc,
     row_inc:=by rw[hTot];exact D₂.row_inc}
  have hP':D₃.P⊆F.Ls:=by rw[←hDP];exact hDP₁
  have hRows':∀p∈D₃.P,D₃.rows p⊆(F.D j).rows p:=by
    intro p hp;rw[←hDR];exact hRows p hp
  have hUsed':D₃.U=D₃.used:=hUsed
  let R:WWLocalLayerRefinement F j ((delta (n+w))^(-η)):=
    {k':=k',k_pos:=hk',D:=D₃,E:=E,P_sub:=hP',rows_sub:=hRows',D_used:=hUsed',
     E_sub:=by rw[←hDU];exact hES,used_sub:=hE}
  have hMass':(F.Ls.card:ℝ)*k≤L*(D₃.P.card:ℝ)*k':=by
    rw[←hDP];exact hMass.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hMret':(k:ℝ)≤L*k':=hMret.trans (mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _))
  have hPret':(F.Ls.card:ℝ)≤L*D₃.P.card:=by rw[←hDP];exact hPret.trans (mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _))
  have hk'le:k'≤k:=by
    obtain ⟨p,hp⟩:=D₃.P_pos
    have H':k'≤((F.D j).rows p).card:=by rw[←D₃.row_card p hp];exact Finset.card_le_card (hRows' p hp)
    exact H'.trans_eq ((F.D j).row_card p (by rw[F.D_points j];exact hP' hp))
  refine ⟨R,hMass',hPU,hEU,hRU,?_,?_,(by exact_mod_cast hk'le : (k':ℝ)≤(k:ℝ)).trans hkHigh,?_⟩
  · intro u hu
    have hMultL:0<L:=by
      have hP0:0 < (F.Ls.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr F.Ls_pos
      by_contra! h
      exact (not_lt_of_ge (hPret'.trans (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)))) hP0
    have he:n+w-w*u=w*(N-u):=by rw[hTot,←Nat.mul_sub_left_distrib]
    have hOriginal:=F.Ls_uniform (N-u) (Nat.sub_le _ _)
    rw[←he] at hOriginal
    have H':=ww_uniform_cover_retained hP' hL hOriginal hPret'
    exact (mul_le_mul_iff_of_pos_left hMultL).mp ((hCover u hu).trans H')
  · have hL':0<L:=by
      have hKR:0 < (k:ℝ):=by exact_mod_cast hk
      by_contra! hn
      exact (not_lt_of_ge (hMret'.trans (mul_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _)))) hKR
    exact (mul_le_mul_iff_of_pos_left hL').mp (hkLow.trans hMret')
  · intro v hv
    have H':=hMult v hv
    exact H'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end
end R532.OS29
