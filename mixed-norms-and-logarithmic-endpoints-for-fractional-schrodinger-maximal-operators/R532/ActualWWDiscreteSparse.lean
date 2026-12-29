module
public import R532.ActualWWAnisotropicQuantity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_two_incident_lines {d C ρ:ℝ}(hd:0 < d)(hC:0  ≤  C)(hρ:0 < ρ)(hρ1:ρ  ≤  1)
    {p q:GridPoint}{T S:TubeLabel}(hSep:ρ < |gridX d T-gridX d S|)
    (hT:|gridX d T|  ≤  1)
    (h1:incidence d C p T)(h2:incidence d C q T)(h3:incidence d C p S)(h4:incidence d C q S):
    gridDist d p q  ≤  6*C*d/ρ:=by
  let a:=gridX d T
  let b:=gridX d S
  let x:=gridX d p-gridX d q
  let y:=gridY d p-gridY d q
  have hA:|a*y-x|  ≤  2*C*d:=by
    unfold incidence at h1 h2
    dsimp[a,x,y]
    have H:=abs_sub_le (gridX d T*gridY d p+gridY d T-gridX d p) 0 (gridX d T*gridY d q+gridY d T-gridX d q)
    simp only [sub_zero,zero_sub,abs_neg] at H
    have he:gridX d T*(gridY d p-gridY d q)-(gridX d p-gridX d q)=
      (gridX d T*gridY d p+gridY d T-gridX d p)-(gridX d T*gridY d q+gridY d T-gridX d q):=by ring
    rw[he]
    linarith
  have hB:|b*y-x|  ≤  2*C*d:=by
    unfold incidence at h3 h4
    dsimp[b,x,y]
    have H:=abs_sub_le (gridX d S*gridY d p+gridY d S-gridX d p) 0 (gridX d S*gridY d q+gridY d S-gridX d q)
    simp only [sub_zero,zero_sub,abs_neg] at H
    rw[show gridX d S*(gridY d p-gridY d q)-(gridX d p-gridX d q)=
      (gridX d S*gridY d p+gridY d S-gridX d p)-(gridX d S*gridY d q+gridY d S-gridX d q) by ring]
    linarith
  have hY:|y| ≤ 4*C*d/ρ:=by
    have he:(a-b)*y=(a*y-x)-(b*y-x):=by ring
    have H:=abs_sub_le (a*y-x) 0 (b*y-x)
    simp only [sub_zero,zero_sub,abs_neg] at H
    rw[←he,abs_mul] at H
    apply (le_div_iff₀ hρ).mpr
    change ρ < |a-b| at hSep
    have hSum:|a*y-x|+|b*y-x| ≤ 4*C*d:=by linarith only [hA,hB]
    exact (by simpa only [mul_comm ρ] using (mul_le_mul_of_nonneg_right hSep.le (abs_nonneg y)).trans (H.trans hSum))
  have hX:|x| ≤ 6*C*d/ρ:=by
    have HH:=abs_sub_le x (a*y) 0
    rw[sub_zero,sub_zero,abs_sub_comm x (a*y),abs_mul] at HH
    have HH':|a| * |y| ≤ |y|:=by simpa using (mul_le_mul_of_nonneg_right hT (abs_nonneg y))
    apply (le_of_mul_le_mul_right ?_ hρ)
    have h₁:|x| ≤ |y|+2*C*d:=by linarith
    have h₂:= (le_div_iff₀ hρ).mp hY
    have h₃:=mul_le_mul_of_nonneg_right h₁ hρ.le
    have h₄:=mul_le_mul_of_nonneg_left hρ1 (show 0 ≤ 2*C*d by positivity)
    field_simp [hρ.ne']
    nlinarith only [h₂,h₃,h₄]
  exact max_le hX (hY.trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC hd.le]) hρ.le))

/-- Genuine finite two-ends sparse estimate, from actual separated
pairs in each shade row and actual KT on the incidence fibers. -/
theorem ww_actual_sparse_pair_count {n M:ℕ}{s A C t K β₀ ρ B:ℝ}
    (hM:0 < M)(hC:1 ≤ C)(hK:1 ≤ K)(ht:0 ≤ t)(hρ:(delta n) ≤ ρ)(hρ1:ρ ≤ 1)
    (hSmall:B*ρ^β₀ ≤ 1/2)
    (D:NiceConfig n s A C M)(hKT:wwPointKT (delta n) t K D.P)
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta n) β₀ B (D.rows p)):
    (M:ℝ)^2*D.P.card/2  ≤  K*(6*C/ρ)^t*(D.U.card:ℝ)^2:=by
  classical
  let d:=delta n
  have hd:0 < d:=delta_pos _
  have hρp:0 < ρ:=hd.trans_le hρ
  let V:=fun p=>(D.rows p).product (D.rows p) |>.filter (fun z=>ρ < |gridX d z.1-gridX d z.2|)
  have hMass:∀p∈D.P,(M:ℝ)^2/2  ≤  (V p).card:=by
    intro p hp
    let W:=fun T=>(D.rows p).filter (fun S=>ρ < |gridX d T-gridX d S|)
    have hEq:V p=(D.rows p).biUnion (fun T=>(W T).image (fun S=>(T,S))):=by
      ext z;constructor
      · intro hz
        obtain ⟨hzP,hzS⟩:=Finset.mem_filter.mp hz
        obtain ⟨hT,hS⟩:=Finset.mem_product.mp hzP
        exact Finset.mem_biUnion.mpr ⟨z.1,hT,Finset.mem_image.mpr ⟨z.2,Finset.mem_filter.mpr ⟨hS,hzS⟩,Prod.eta _⟩⟩
      · intro hz
        obtain ⟨T,hT,hz⟩:=Finset.mem_biUnion.mp hz
        obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT,(Finset.mem_filter.mp hS).1⟩,(Finset.mem_filter.mp hS).2⟩
    have hW:∀T∈D.rows p,(M:ℝ)/2 ≤ (W T).card:=by
      intro T hT
      have H:=hCoarse p hp (gridX d T) ρ le_rfl
      rw[D.row_card p hp] at H
      have he: (W T).card+((D.rows p).filter (fun S=>|gridX d S-gridX d T| ≤ ρ)).card=M:=by
        have H':=Finset.card_filter_add_card_filter_not (s:=D.rows p) (fun S=>ρ < |gridX d T-gridX d S|)
        have hEq':(W T).card+((D.rows p).filter (fun S=>|gridX d S-gridX d T|≤ρ)).card=(D.rows p).card:=by
          simpa only [W,not_lt,abs_sub_comm] using H'
        exact hEq'.trans (D.row_card p hp)
      have HH:=mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg (α:=ℝ) M)
      have hR:((W T).card:ℝ)+(((D.rows p).filter (fun S=>|gridX d S-gridX d T| ≤ ρ)).card:ℝ)=M:=by exact_mod_cast he
      linarith
    have hDisj:(↑(D.rows p):Set TubeLabel).PairwiseDisjoint (fun T=>(W T).image (fun S=>(T,S))):=by
      intro T hT S hS he;change Disjoint ((W T).image (fun x=>(T,x))) ((W S).image (fun x=>(S,x)));rw[Finset.disjoint_left];intro z hz hz'
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨y,hy,he'⟩:=Finset.mem_image.mp hz'
      exact he (congrArg Prod.fst he').symm
    rw[hEq,Finset.card_biUnion hDisj,Nat.cast_sum]
    calc
      _=∑T∈D.rows p,(M:ℝ)/2:=by simp[nsmul_eq_mul,D.row_card p hp];ring
      _ ≤ _:=Finset.sum_le_sum (fun T hT=>by
        rw[Finset.card_image_of_injective _ (fun x y he=>congrArg Prod.snd he)]
        exact hW T hT)
  have hSub:∀p∈D.P,V p⊆D.U.product D.U:=by
    intro p hp z hz
    obtain ⟨hzP,hzS⟩:=Finset.mem_filter.mp hz
    obtain ⟨hT,hS⟩:=Finset.mem_product.mp hzP
    exact Finset.mem_product.mpr ⟨D.row_sub p hp hT,D.row_sub p hp hS⟩
  have hCap:∀z∈D.U.product D.U,((fiber D.P V z).card:ℝ) ≤ K*(6*C/ρ)^t:=by
    intro z hz
    let Q:=fiber D.P V z
    by_cases hQ:Q.Nonempty
    · obtain ⟨p,hp⟩:=hQ
      have hp':p∈D.P∧z∈V p:=by simpa only [Q,fiber,Finset.mem_filter] using hp
      obtain ⟨hPM,hSep⟩:=Finset.mem_filter.mp hp'.2
      obtain ⟨hPT,hPS⟩:=Finset.mem_product.mp hPM
      have hSub':Q⊆D.P.filter (fun q=>gridDist d p q ≤ 6*C*d/ρ):=by
        intro q hq
        have hq':q∈D.P∧z∈V q:=by simpa only [Q,fiber,Finset.mem_filter] using hq
        obtain ⟨hQM,hSep'⟩:=Finset.mem_filter.mp hq'.2
        obtain ⟨hQT,hQS⟩:=Finset.mem_product.mp hQM
        exact Finset.mem_filter.mpr ⟨hq'.1,ww_actual_two_incident_lines hd (zero_le_one.trans hC) hρp hρ1 hSep
          (D.row_inc p hp'.1 z.1 hPT).2 (D.row_inc p hp'.1 z.1 hPT).1 (D.row_inc q hq'.1 z.1 hQT).1
          (D.row_inc p hp'.1 z.2 hPS).1 (D.row_inc q hq'.1 z.2 hQS).1⟩
      have hRad:d ≤ 6*C*d/ρ:=by
        apply (le_div_iff₀ hρp).mpr
        nlinarith [mul_le_mul_of_nonneg_left hρ1 hd.le,mul_le_mul_of_nonneg_right hC hd.le]
      have hH:=hKT p (6*C*d/ρ) hRad
      have he:6*C*d/ρ/d=6*C/ρ:=by field_simp [hd.ne',hρp.ne'] <;> ring
      rw[he] at hH
      exact (by exact_mod_cast Finset.card_le_card hSub' : (Q.card:ℝ) ≤ _).trans hH
    · change (Q.card:ℝ) ≤ _
      rw[Finset.not_nonempty_iff_eq_empty.mp hQ,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg (by positivity) _)
  calc
    _=∑p∈D.P,(M:ℝ)^2/2:=by simp[nsmul_eq_mul];ring
    _ ≤ ∑p∈D.P,((V p).card:ℝ):=Finset.sum_le_sum hMass
    _=∑z∈D.U.product D.U,((fiber D.P V z).card:ℝ):=(fiber_card_sum D.P (D.U.product D.U) V hSub).symm
    _ ≤ ∑z∈D.U.product D.U,K*(6*C/ρ)^t:=Finset.sum_le_sum hCap
    _=_:=by simp[nsmul_eq_mul,Finset.card_product];ring

end
end R532.OS29
