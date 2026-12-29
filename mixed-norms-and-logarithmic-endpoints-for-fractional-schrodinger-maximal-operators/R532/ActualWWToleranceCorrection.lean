module
public import R532.ActualWWGridInductionInterface

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def wwCorrectedTube (d:ℝ)(p:GridPoint)(T:TubeLabel):TubeLabel:=
    (T.1,⌊(gridX d p-gridX d T*gridY d p)/d⌋)

theorem ww_corrected_incidence {d C:ℝ}(hd:0 < d){p:GridPoint}{T:TubeLabel}
    (hT:incidence d C p T):
    incidence d 1 p (wwCorrectedTube d p T) ∧
      |((wwCorrectedTube d p T).2:ℝ)-(T.2:ℝ)| ≤ C+1:=by
  let x:ℝ:=(gridX d p-gridX d T*gridY d p)/d
  let z:ℤ:=⌊x⌋
  have h1:(z:ℝ) ≤ x:=Int.floor_le _
  have h2:x<(z:ℝ)+1:=Int.lt_floor_add_one _
  have he:gridX d T*gridY d p+d*x-gridX d p=0:=by dsimp[x];field_simp [hd.ne'] <;> ring
  have hE:gridX d T*gridY d p+gridY d T-gridX d p=d*((T.2:ℝ)-x):=by
    change gridX d T*gridY d p+d*(T.2:ℝ)-gridX d p=d*((T.2:ℝ)-x)
    nlinarith only [he]
  unfold incidence at hT
  rw[hE,abs_mul,abs_of_pos hd] at hT
  have hD:|(T.2:ℝ)-x| ≤ C:=(mul_le_mul_iff_right₀ hd).mp (by simpa [mul_comm] using hT)
  constructor
  · unfold incidence
    have hh:gridX d (wwCorrectedTube d p T)=gridX d T:=rfl
    rw[hh]
    change |gridX d T*gridY d p+d*(z:ℝ)-gridX d p| ≤ 1*d
    exact abs_le.mpr ⟨by nlinarith only [he,mul_le_mul_of_nonneg_left h2.le hd.le],
      by nlinarith only [he,mul_le_mul_of_nonneg_left h1 hd.le,hd.le]⟩
  · change |(z:ℝ)-(T.2:ℝ)| ≤ C+1
    exact (abs_sub_le (z:ℝ) x (T.2:ℝ)).trans (by rw[abs_sub_comm x];rw[abs_of_nonpos (sub_nonpos.mpr h1)];linarith)

theorem ww_corrected_grid {n M:ℕ}{s A C β Γ ρ β₀ B:ℝ}(hC:1 ≤ C)(hM:0 < M)
    (D:NiceConfig n s A C M)
    (hAbs:∀p∈D.P,wwRowKT (delta n) β Γ (D.rows p))
    (hRel:∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p)):
    ∃m:ℕ,0 < m∧∃E:NiceConfig n 0 1 1 m,
      E.P=D.P ∧ (M:ℝ) ≤ (2*C+1)*m ∧ (E.U.card:ℝ) ≤ (2*C+5)*D.U.card ∧
      (∀p∈E.P,wwRowKT (delta n) β Γ (E.rows p)) ∧
      ∀p∈E.P,wwRowCoarse ρ (delta n) β₀ (B*(2*C+1)) (E.rows p):=by
  classical
  let d:=delta n
  have hd:=delta_pos n
  let m:=⌈(M:ℝ)/(2*C+1)⌉₊
  have hm₀:0 < (M:ℝ)/(2*C+1):=div_pos (by exact_mod_cast hM) (by positivity)
  have hm:0 < m:=Nat.ceil_pos.mpr hm₀
  have hMret:(M:ℝ) ≤ (2*C+1)*(m:ℝ):=by
    have H:(M:ℝ)/(2*C+1)≤(m:ℝ):=Nat.le_ceil _
    exact (by simpa [mul_comm] using (div_le_iff₀ (show 0 < 2*C+1 by positivity)).mp H)
  let V:=fun p:GridPoint=>(D.rows p).image (wwCorrectedTube d p)
  have hV:∀p∈D.P,m ≤ (V p).card:=by
    intro p hp
    have H':=tube_card_from_slopes hd (zero_le_one.trans hC) p (D.rows p) (fun T hT=>(D.row_inc p hp T hT).1)
    have hSub:(D.rows p).image Prod.fst⊆(V p).image Prod.fst:=by
      intro a ha;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
      exact Finset.mem_image.mpr ⟨wwCorrectedTube d p T,Finset.mem_image_of_mem _ hT,rfl⟩
    rw[D.row_card p hp] at H'
    apply Nat.ceil_le.mpr
    have hCount:(((D.rows p).image Prod.fst).card:ℝ)≤((V p).card:ℝ):=by
      exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
    exact (div_le_iff₀ (show 0<2*C+1 by positivity)).mpr (H'.trans ((mul_le_mul_of_nonneg_left hCount (by positivity)).trans_eq (by ring)))
  let rows:=fun p:GridPoint=>if hp:p∈D.P then (Finset.exists_subset_card_eq (hV p hp)).choose else ∅
  have hRows:∀p∈D.P,rows p⊆V p∧(rows p).card=m:=by
    intro p hp;dsimp[rows];rw[dif_pos hp];exact (Finset.exists_subset_card_eq (hV p hp)).choose_spec
  let E:NiceConfig n 0 1 1 m:=
    {P:=D.P,U:=D.P.biUnion rows,rows:=rows,P_pos:=D.P_pos,P_box:=D.P_box,
     row_card:=fun p hp=>(hRows p hp).2,
     row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩,
     row_nc:=by
       intro p hp a r hr
       simp only [Real.rpow_zero,mul_one,one_mul]
       exact_mod_cast Finset.card_filter_le _ _,
     row_inc:=by
       intro p hp T hT
       obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp ((hRows p hp).1 hT)
       have hI:=D.row_inc p hp U hU
       exact ⟨(ww_corrected_incidence hd hI.1).1,hI.2⟩}
  let J:ℕ:=⌈C+1⌉₊
  let S:=Finset.Icc (-(J:ℤ)) (J:ℤ)
  have hJ:(J:ℝ) ≤ C+2:=by dsimp[J];exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ C+1)).le.trans_eq (by ring)
  have hS:(S.card:ℝ) ≤ 2*C+5:=by
    have he:S.card=2*J+1:=by simp[S,Int.card_Icc];omega
    rw[he];push_cast;linarith
  have hUS:E.U⊆(D.U.product S).image (fun x=>(x.1.1,x.1.2+x.2)):=by
    intro T hT
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp ((hRows p hp).1 hT')
    let z:= (wwCorrectedTube d p U).2-U.2
    have hZ: |(z:ℝ)| ≤ C+1:=by
      dsimp[z];push_cast;exact (ww_corrected_incidence hd (D.row_inc p hp U hU).1).2
    have hCeil:C+1 ≤ (J:ℝ):=Nat.le_ceil _
    have hzS:z∈S:=by
      apply Finset.mem_Icc.mpr
      constructor
      · exact_mod_cast (by linarith [(abs_le.mp hZ).1,hCeil] : -(J:ℝ) ≤ (z:ℝ))
      · exact_mod_cast (by linarith [(abs_le.mp hZ).2,hCeil] : (z:ℝ) ≤ (J:ℝ))
    exact Finset.mem_image.mpr ⟨(U,z),Finset.mem_product.mpr ⟨D.row_sub p hp hU,hzS⟩,Prod.ext rfl (by dsimp[z];ring)⟩
  have hCard:(E.U.card:ℝ) ≤ (2*C+5)*D.U.card:=by
    calc
      _ ≤ ((D.U.product S).card:ℝ):=by exact_mod_cast (Finset.card_le_card hUS).trans Finset.card_image_le
      _ ≤ _:=by rw[show (D.U.product S).card=D.U.card*S.card by exact Finset.card_product _ _,Nat.cast_mul];exact (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)).trans_eq (by ring)
  have hFilter:∀p∈D.P,∀a r:ℝ,((rows p).filter (fun T=>|gridX d T-a| ≤ r)).card ≤ ((D.rows p).filter (fun T=>|gridX d T-a| ≤ r)).card:=by
    intro p hp a r
    have H':(rows p).filter (fun T=>|gridX d T-a| ≤ r)⊆((D.rows p).filter (fun T=>|gridX d T-a| ≤ r)).image (wwCorrectedTube d p):=by
      intro T hT
      obtain ⟨hT,hF⟩:=Finset.mem_filter.mp hT
      obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp ((hRows p hp).1 hT)
      exact Finset.mem_image.mpr ⟨U,Finset.mem_filter.mpr ⟨hU,hF⟩,rfl⟩
    exact (Finset.card_le_card H').trans Finset.card_image_le
  refine ⟨m,hm,E,rfl,hMret,hCard,?_,?_⟩
  · intro p hp a r hr
    exact (by exact_mod_cast hFilter p hp a r : _ ≤ _).trans (hAbs p hp a r hr)
  · intro p hp a r hr
    have H':=hRel p hp a r hr
    rw[D.row_card p hp] at H'
    have hCoeff:0 ≤ B*r^β₀:=by
      by_contra! hn
      have h0:0 ≤ (((D.rows p).filter (fun T=>|gridX d T-a| ≤ r)).card:ℝ):=Nat.cast_nonneg _
      nlinarith [mul_neg_of_neg_of_pos hn (show (0:ℝ)<M by exact_mod_cast hM)]
    exact (by exact_mod_cast hFilter p hp a r : _ ≤ _).trans (H'.trans ((mul_le_mul_of_nonneg_left hMret hCoeff).trans_eq (by rw[E.row_card p hp];ring)))

end
end R532.OS29
