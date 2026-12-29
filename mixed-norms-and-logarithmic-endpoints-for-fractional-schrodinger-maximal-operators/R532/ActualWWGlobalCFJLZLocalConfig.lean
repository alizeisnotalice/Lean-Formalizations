module
public import R532.ActualWWGlobalCFJLZLocalRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual local physical grid packet. Each original line contributes
an honest subset of one chosen physical cell, with genuine two-ends
counts. -/
structure WWCFJLZLocalRows (n m J:ℕ)(β γ Γ B X:ℝ)(Q:TubeLabel)(P U:Finset GridPoint) where
  rows : GridPoint → Finset TubeLabel
  sub : ∀p ∈ P,rows p⊆tubeFiber m U Q
  size : ∀p ∈ P,X ≤ (rows p).card ∧ (rows p).card ≤ 2^J
  inc : ∀p ∈ P,∀T ∈ rows p,incidence (delta (n+m)) 4 p T
  absolute : ∀p ∈ P,∀a r:ℝ,delta (n+m) ≤ r →
    ((wwGlobalHorizontalWindow (delta (n+m)) (rows p) a r).card:ℝ) ≤ Γ*(r/delta (n+m))^β
  relative : ∀p ∈ P,∀a r:ℝ,delta (n+m) ≤ r →
    ((wwGlobalHorizontalWindow (delta (n+m)) (rows p) a r).card:ℝ) ≤ B*(r/delta n)^γ*(rows p).card

theorem wwCFJLZ_local_config (n m J:ℕ)(Q:TubeLabel)(P U:Finset GridPoint){t β γ Γ B X K:ℝ}
    (ht:0<t)(ht2:t<2)(hβ:0 ≤ β)(hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hΓ:0 ≤ Γ)(hB:0 ≤ B)(hX:0<X)(hK:1 ≤ K)
    (hQ:|gridX (delta n) Q| ≤ 1)(hSmall:4*delta m ≤ 1)(hP:P.Nonempty)
    (hBox:∀p ∈ P,inBox (n+m) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → ((P.filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (n+m))^t)
    (R:WWCFJLZLocalRows n m J β γ Γ B X Q P U):
    ∃M:ℕ,0<M∧X/2 ≤ (M:ℝ)∧∃D:NiceConfig (m+3) 0 1 6 M,
      (P.card:ℝ) ≤ (J+1:ℝ)*(23040*K*(delta n)^(-t))*D.P.card ∧
      (∀q:GridPoint,∀r:ℝ,delta (m+3) ≤ r → ((D.P.filter (fun p=>gridDist (delta (m+3)) q p ≤ r)).card:ℝ) ≤ 140*(r/delta (m+3))^t)∧
      (∀p ∈ D.P,∀a r:ℝ,delta (m+3) ≤ r → ((wwGlobalHorizontalWindow (delta (m+3)) (D.rows p) a r).card:ℝ) ≤ Γ*(r/delta (m+3))^β)∧
      (∀p ∈ D.P,∀a r:ℝ,delta (m+3) ≤ r → ((wwGlobalHorizontalWindow (delta (m+3)) (D.rows p) a r).card:ℝ) ≤ 16*B*r^γ*(D.rows p).card)∧
      D.U.card ≤ (tubeFiber m U Q).card:=by
  obtain ⟨S,hS,hS0,hSM,M,hM,hMsize⟩:=uniform_cardinality_bucket P hP (fun p=>(R.rows p).card) J
    (fun p hp=>⟨by exact_mod_cast hX.trans_le (R.size p hp).1,(R.size p hp).2⟩)
  obtain ⟨p0,hp0⟩:=hS0
  have hMX:X/2 ≤ (M:ℝ):=by
    have H:= (R.size p0 (hS hp0)).1
    have H':((R.rows p0).card:ℝ)<2*M:=by exact_mod_cast (hMsize p0 hp0).2
    linarith
  let f:=wwGlobalUnpaddedLine n m Q
  have hfBox:∀p ∈ S,inBox (m+3) (f p):=by
    intro p hp
    have hNon:(R.rows p).Nonempty:=Finset.card_pos.mp (hM.trans_le (hMsize p hp).1)
    obtain ⟨T,hT⟩:=hNon
    exact wwCFJLZ_physicalCell_point_box n m Q T p (Finset.mem_filter.mp (R.sub p (hS hp) hT)).2 hSmall (hBox p (hS hp)) (R.inc p (hS hp) T hT)
  have hSKT:∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → ((S.filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (n+m))^t:=fun q r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS) : (_:ℝ) ≤ _).trans (hKT q r hr)
  have hWKT:=wwCFJLZ_local_chart_weighted_KT n m Q S ht ht2 hK hQ hSKT
  obtain ⟨C,hC,hCM,hCKT⟩:=wwGlobal_weighted_KT_select (m+3) ht ht2 (show 0<64*K*(delta n)^(-t) by exact mul_pos (mul_pos (by norm_num) (by linarith)) (Real.rpow_pos_of_pos (delta_pos _) _)) S f hfBox hWKT
  have hC0:C.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero,mul_zero] at hCM
    have H:0<(S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (show S.Nonempty from ⟨p0,hp0⟩)
    linarith
  have hInv:∀q ∈ C,∃p ∈ S,f p=q:=fun q hq=>Finset.mem_image.mp (hC hq)
  let p:GridPoint → GridPoint:=fun q=>if hq:q ∈ C then Classical.choose (hInv q hq) else (0,0)
  have hp:∀q ∈ C,p q ∈ S∧f (p q)=q:=by intro q hq;unfold p;rw [dif_pos hq];exact Classical.choose_spec (hInv q hq)
  have hTrim:∀q,∃V:Finset TubeLabel,q ∈ C → V⊆R.rows (p q)∧V.card=M:=by
    intro q;by_cases hq:q ∈ C
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (hMsize (p q) (hp q hq).1).1
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun h=>False.elim (hq h)⟩
  choose V hV using hTrim
  have hcV:∀q ∈ C,∀T ∈ V q,coarseLabel m T=Q:=
    fun q hq T hT=>(Finset.mem_filter.mp (R.sub (p q) (hS (hp q hq).1) ((hV q hq).1 hT))).2
  let W:=fun q=>(V q).image (wwCFJLZLocalTube m)
  let Uc:=C.biUnion W
  let D:NiceConfig (m+3) 0 1 6 M:=
    { P:=C,U:=Uc,rows:=W,P_pos:=hC0,P_box:=fun q hq=>by rw [←(hp q hq).2];exact hfBox (p q) (hp q hq).1,
      row_sub:=fun q hq T hT=>Finset.mem_biUnion.mpr ⟨q,hq,hT⟩,
      row_card:=fun q hq=>by rw [wwCFJLZ_local_row_card m Q (V q) (hcV q hq),(hV q hq).2],
      row_nc:=fun q hq a r hr=>by rw [Real.rpow_zero,mul_one,one_mul];exact_mod_cast Finset.card_filter_le _ _,
      row_inc:=fun q hq T hT=>by
        obtain ⟨T',hT',rfl⟩:=Finset.mem_image.mp hT
        have H:=wwCFJLZ_physicalCell_incidence n m Q T' (p q) (hcV q hq T' hT') (R.inc (p q) (hS (hp q hq).1) T' ((hV q hq).1 hT'))
        change incidence (delta (m+3)) (4+2) (f (p q)) (wwCFJLZLocalTube m T') at H
        rw [(hp q hq).2] at H
        have hS:=wwCFJLZ_physicalTubeChart_box m T'
        exact ⟨by norm_num at H ⊢;exact H,abs_le.mpr ⟨by linarith [hS.1],hS.2.1.le⟩⟩ }
  refine ⟨M,hM,hMX,D,?_,hCKT,?_,?_,?_⟩
  · change (P.card:ℝ) ≤ (J+1:ℝ)*(23040*K*(delta n)^(-t))*C.card
    calc
      _ ≤ (J+1:ℝ)*S.card:=hSM
      _ ≤ (J+1:ℝ)*(360*(64*K*(delta n)^(-t))*C.card):=mul_le_mul_of_nonneg_left hCM (by positivity)
      _=_:=by ring
  · intro q hq
    have hQ':p q ∈ P:=hS (hp q hq).1
    have hAbs:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V q) a r).card:ℝ) ≤ Γ*(r/delta (n+m))^β:=
      fun a r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hV q hq).1) : (_:ℝ) ≤ _).trans (R.absolute (p q) hQ' a r hr)
    have hRel:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V q) a r).card:ℝ) ≤
      (2*B)*(r/delta n)^γ*(V q).card:=by
      intro a r hr
      have H:=R.relative (p q) hQ' a r hr
      have hSize:((R.rows (p q)).card:ℝ) ≤ 2*(V q).card:=by rw [(hV q hq).2];exact_mod_cast (hMsize (p q) (hp q hq).1).2.le
      exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hV q hq).1) : (_:ℝ) ≤ _).trans
        (H.trans (by convert mul_le_mul_of_nonneg_left hSize (show 0 ≤ B*(r/delta n)^γ from mul_nonneg hB (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _)) using 1 <;> ring))
    exact (wwCFJLZ_local_row_bounds n m Q (V q) (hcV q hq) hβ hγ hγ1 hΓ (by positivity:0 ≤ 2*B) hAbs hRel).1
  · intro q hq
    have hQ':p q ∈ P:=hS (hp q hq).1
    have hAbs:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V q) a r).card:ℝ) ≤ Γ*(r/delta (n+m))^β:=
      fun a r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hV q hq).1) : (_:ℝ) ≤ _).trans (R.absolute (p q) hQ' a r hr)
    have hRel:∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V q) a r).card:ℝ) ≤
      (2*B)*(r/delta n)^γ*(V q).card:=by
      intro a r hr
      have H:=R.relative (p q) hQ' a r hr
      have hSize:((R.rows (p q)).card:ℝ) ≤ 2*(V q).card:=by rw [(hV q hq).2];exact_mod_cast (hMsize (p q) (hp q hq).1).2.le
      exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hV q hq).1) : (_:ℝ) ≤ _).trans
        (H.trans (by convert mul_le_mul_of_nonneg_left hSize (show 0 ≤ B*(r/delta n)^γ from mul_nonneg hB (Real.rpow_nonneg (div_nonneg ((delta_pos _).le.trans hr) (delta_pos _).le) _)) using 1 <;> ring))
    intro a r hr
    exact ((wwCFJLZ_local_row_bounds n m Q (V q) (hcV q hq) hβ hγ hγ1 hΓ (by positivity:0 ≤ 2*B) hAbs hRel).2 a r hr).trans_eq (by ring)
  · have hSub:Uc⊆(tubeFiber m U Q).image (wwCFJLZLocalTube m):=by
      intro T hT
      obtain ⟨q,hq,hT⟩:=Finset.mem_biUnion.mp hT
      obtain ⟨T',hT',rfl⟩:=Finset.mem_image.mp hT
      exact Finset.mem_image_of_mem _ (R.sub (p q) (hS (hp q hq).1) ((hV q hq).1 hT'))
    exact (Finset.card_le_card hSub).trans Finset.card_image_le

end
end R532.OS29
