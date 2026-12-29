module
public import R532.ActualWWGlobalCFJLZGridReduction

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 6500000

theorem wwCFJLZ_row_card_upper (N:ℕ)(p:GridPoint)(Y:Finset TubeLabel)
    (hI:∀T ∈ Y,incidence (delta N) 4 p T∧|gridX (delta N) T| ≤ 1):
    Y.card ≤ 2^(N+5):=by
  have hCount:=tube_card_from_slopes (delta_pos N) (by norm_num:0 ≤ (4:ℝ)) p Y (fun T hT=>(hI T hT).1)
  have hSlope:=integer_interval_count (delta N) (delta_pos N) 0 1 (by norm_num) (Y.image Prod.fst) (by
    intro a ha
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ha
    simpa [gridX] using (hI T hT).2)
  have hd:0<delta N:=delta_pos _
  have hN:delta N ≤ 1:=delta_le_one _
  have hScale:delta N*(2^(N+5):ℝ)=32:=by
    rw [pow_add,←mul_assoc]
    have H:=delta_mul_base N
    unfold gridBase at H
    norm_cast at H
    rw [show delta N*(2:ℝ)^N=1 by exact_mod_cast H]
    norm_num
  have hA:(Y.card:ℝ) ≤ 9*(2/delta N+1):=hCount.trans (by linarith [hSlope])
  have hB:9*(2/delta N+1) ≤ (2:ℝ)^(N+5):=by
    apply (le_of_mul_le_mul_left ?_ hd)
    rw [hScale]
    field_simp [hd.ne']
    nlinarith
  exact_mod_cast hA.trans hB

/-- All physical rounding, actual row geometry and finite label
multiplicity. The only analytic input is WWCFJLZGridGain. -/
theorem wwCFJLZ_physical_grid_reduction {α:Type*}[DecidableEq α]
    (N:ℕ){δ η t γ u B F V e c:ℝ}(hδ:0<δ)(hδ1:δ ≤ 1)(hη:0<η)(ht:0<t)(ht2:t<2)
    (hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hGap:γ<η-η^2)(hu:0<u)(hB:0<B)(hF:1 ≤ F)(hV:0 ≤ V)
    (he:0 ≤ e)(he1:e ≤ 1)(hc:0<c)(hWW:WWCFJLZGridGain t γ e c)
    (hdlo:wwCFJLZScale V*δ/16 ≤ delta N)(hdhi:delta N ≤ wwCFJLZScale V*δ/8)
    (hSmall:(18/wwCFJLZScale V)^η*δ^(η*(η-γ)-η^3)<1)(hMesh:4*delta N ≤ δ^η)
    (T:Finset (ℝ×ℝ))(hT:T.Nonempty)(hBox:(↑T:Set (ℝ×ℝ))⊆Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)
    (hSep:∀z ∈ T,∀w ∈ T,z≠w → δ^2 ≤ (z.1-w.1)^2+(z.2-w.2)^2)
    (hBall:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → ((T.filter (fun z=>z ∈ cfjlzEuclideanBall q r)).card:ℝ) ≤ 35*(r/δ)^t)
    (v b:α → ℝ)(L:(ℝ×ℝ) → Finset α)(A:Finset α)
    (hLA:∀z ∈ T,L z⊆A∧u ≤ ((L z).card:ℝ))
    (hIv:∀z ∈ T,∀a ∈ L z,|v a| ≤ V ∧ |z.1-z.2*v a-b a| ≤ F*δ)
    (hSv:∀z ∈ T,∀a ∈ L z,∀b ∈ L z,a≠b → 10*δ ≤ |v a-v b|)
    (hAbs:∀z ∈ T,∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 →
       (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ B*((b-a)/δ)^(min t (2-t)))
    (hRel:∀z ∈ T,∀a b:ℝ,δ ≤ b-a → b-a ≤ 1 →
       (((L z).filter (fun l=>v l ∈ Icc a b)).card:ℝ) ≤ ((L z).card:ℝ)*δ^(-η^3)*(b-a)^η):
    c*(delta N)^e*wwGlobalQuantity (delta N) t (3*(⌈2*V⌉₊+1:ℝ)*B) u T.card ≤
       ((8*10^9:ℝ)*(N+1)*(N+6)*140*δ^(-η*(t+3*γ)/2))*(35*F*A.card):=by
  let κ:=wwCFJLZScale V
  have hκ:0<κ:=wwCFJLZScale_pos hV
  obtain ⟨hκ1,hκV⟩:=wwCFJLZScale_bound hV
  have hd:0<delta N:=delta_pos _
  have hd8:delta N ≤ 1/8:=by nlinarith [hdhi,mul_le_mul_of_nonneg_left hδ1 hκ.le,hκ1]
  let Γ:=3*(⌈2*V⌉₊+1:ℝ)*B
  have hΓ:1 ≤ Γ:=by
    obtain ⟨z,hz⟩:=hT
    have hL0:0<((L z).card:ℝ):=hu.trans_le (hLA z hz).2
    obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<(L z).card by exact_mod_cast hL0)
    have hCard:1 ≤ (((L z).filter (fun l=>v l ∈ Icc (v a) (v a+δ))).card:ℝ):=by
      have hA:a ∈ (L z).filter (fun l=>v l ∈ Icc (v a) (v a+δ)):=Finset.mem_filter.mpr ⟨ha,⟨le_rfl,by linarith⟩⟩
      exact_mod_cast Finset.card_pos.mpr ⟨a,hA⟩
    have H:=hAbs z hz (v a) (v a+δ) (by linarith) (by linarith)
    rw [show v a+δ-v a=δ by ring,div_self hδ.ne',Real.one_rpow,mul_one] at H
    have hB1:1 ≤ B:=hCard.trans H
    unfold Γ
    have hN:1 ≤ (⌈2*V⌉₊+1:ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) ⌈2*V⌉₊]
    nlinarith [mul_le_mul hN hB1 (by norm_num:0 ≤ (1:ℝ)) (by positivity:0 ≤ (⌈2*V⌉₊+1:ℝ))]
  let f:=wwCFJLZGridPoint N κ
  let P:=T.image f
  let U:=T.biUnion (fun z=>wwCFJLZRow N κ z v (L z))
  have hP:P.Nonempty:=hT.image _
  have hPC:P.card=T.card:=Finset.card_image_of_injOn (wwCFJLZGridPoint_inj N hκ hκ1 hδ hdhi T hSep)
  have hInv:∀p ∈ P,∃z ∈ T,f z=p:=fun p hp=>Finset.mem_image.mp hp
  let z(p:GridPoint):ℝ×ℝ:=if hp:p ∈ P then Classical.choose (hInv p hp) else (0,0)
  have hz:∀p ∈ P,z p ∈ T∧f (z p)=p:=by intro p hp;unfold z;rw [dif_pos hp];exact Classical.choose_spec (hInv p hp)
  let Y(p:GridPoint):Finset TubeLabel:=wwCFJLZRow N κ (z p) v (L (z p))
  have hYC:∀p ∈ P,(Y p).card=(L (z p)).card:=fun p hp=>Finset.card_image_of_injOn (wwCFJLZGridTube_inj N hκ hδ hdhi (z p) v (L (z p)) (hSv (z p) (hz p hp).1))
  have hI:∀p ∈ P,∀T' ∈ Y p,incidence (delta N) 4 p T'∧|gridX (delta N) T'| ≤ 1:=by
    intro p hp T' hT'
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hT'
    have hI':=wwCFJLZGrid_incidence N hκ hκ1 hV hκV hd8 (hIv (z p) (hz p hp).1 a ha).1 (hBox (hz p hp).1)
    change incidence (delta N) 4 (f (z p)) (wwCFJLZGridTube N κ (z p) (v a)) at hI'
    rw [(hz p hp).2] at hI'
    exact ⟨hI',wwCFJLZGridTube_slope N hκ hV hκV hd8 (hIv (z p) (hz p hp).1 a ha).1 (z p)⟩
  have hY:∀p ∈ P,u ≤ ((Y p).card:ℝ):=fun p hp=>by rw [hYC p hp];exact (hLA (z p) (hz p hp).1).2
  have hJ:∀p ∈ P,(Y p).card ≤ 2^(N+5):=fun p hp=>wwCFJLZ_row_card_upper N p (Y p) (hI p hp)
  have hYU:∀p ∈ P,Y p⊆U:=fun p hp T' hT'=>Finset.mem_biUnion.mpr ⟨z p,(hz p hp).1,hT'⟩
  have hAbs':∀p ∈ P,∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (Y p) a r).card:ℝ) ≤ Γ*(r/delta N)^(min t (2-t)):=by
    intro p hp
    exact wwCFJLZ_row_absolute N hκ hδ hδ1 hdlo hdhi (le_min ht.le (by linarith))
      (by by_cases h:t ≤ 1 <;> simp [min_def] <;> split <;> linarith) hB.le hV
      (z p) v (L (z p)) (fun a ha=>(hIv (z p) (hz p hp).1 a ha).1) (hAbs (z p) (hz p hp).1)
  have hRel':∀p ∈ P,∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (Y p) a r).card:ℝ) ≤
      (18/κ)^η*(Y p).card*δ^(-η^3)*r^η:=by
    intro p hp a r hr
    have H:=wwCFJLZ_row_relative N hκ hδ hδ1 hη.le hdlo hdhi (z p) v (L (z p)) (hSv (z p) (hz p hp).1) (hRel (z p) (hz p hp).1) a r hr
    exact H.trans_eq (by ring)
  have hBox':∀p ∈ P,inBox N p:=by intro p hp;rw [←(hz p hp).2];exact wwCFJLZGridPoint_box N hκ hκ1 (hBox (hz p hp).1)
  have H:=wwCFJLZ_grid_reduction N (N+5) P U hδ hδ1 hη ht ht2 hγ hγ1 hGap hu
    (Real.rpow_pos_of_pos (by positivity:0<18/κ) _) hΓ (by norm_num:1 ≤ (140:ℝ)) he he1 hc hWW hSmall hMesh
    hP hBox' (wwCFJLZGridPoint_KT N hκ hκ1 hδ hδ1 hdlo hdhi ht ht2 T hBox hBall) Y hYU hY hJ hI hAbs' hRel'
  have hU:=wwCFJLZ_union_label_count N hκ hδ hdlo hF T A v b L (fun z hz=>(hLA z hz).1) (fun z hz a ha=>(hIv z hz a ha).2)
  rw [hPC] at H
  apply H.trans
  push_cast
  have hCoef:0 ≤ (8*10^9:ℝ)*(N+1)*(N+6)*140*δ^(-η*(t+3*γ)/2):=by positivity
  convert mul_le_mul_of_nonneg_left hU hCoef using 1 <;> ring

end
end R532.OS29
