module
public import R532.ActualWWGlobalCFJLZLocalGain

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

structure WWCFJLZSelectedRow (N J:ℕ)(δ η γ β Γ u:ℝ)(p:GridPoint)(U:Finset TubeLabel) where
  n:ℕ
  n_le:n ≤ N
  radius:δ^η ≤ delta n
  Q:TubeLabel
  Q_mem:Q ∈ U.image (coarseLabel (N-n))
  Q_slope:|gridX (delta n) Q| ≤ 1
  row:Finset TubeLabel
  sub:row⊆tubeFiber (N-n) U Q
  card:u*(delta n)^γ/65 ≤ (row.card:ℝ) ∧ row.card ≤ 2^J
  inc:∀T ∈ row,incidence (delta N) 4 p T
  absCount:∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) row a r).card:ℝ) ≤ Γ*(r/delta N)^β
  relCount:∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) row a r).card:ℝ) ≤ 260*(r/delta n)^γ*row.card

theorem wwCFJLZ_selected_row (N J:ℕ){δ η γ β Γ u C:ℝ}(hδ:0<δ)(hδ1:δ ≤ 1)(hη:0<η)
    (hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hGap:γ<η-η^2)(hu:0<u)(hC:0<C)
    (hSmall:C*δ^(η*(η-γ)-η^3)<1)
    (p:GridPoint)(hp:inBox N p)(U Y:Finset TubeLabel)(hYU:Y⊆U)
    (hY:u ≤ (Y.card:ℝ))(hJ:Y.card ≤ 2^J)
    (hI:∀T ∈ Y,incidence (delta N) 4 p T∧|gridX (delta N) T| ≤ 1)
    (hAbs:∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) Y a r).card:ℝ) ≤ Γ*(r/delta N)^β)
    (hRel:∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) Y a r).card:ℝ) ≤ C*Y.card*δ^(-η^3)*r^η):
    Nonempty (WWCFJLZSelectedRow N J δ η γ β Γ u p U):=by
  have hY0:0<(Y.card:ℝ):=hu.trans_le hY
  have hYN:Y.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hY0)
  obtain ⟨n,hn,a,W,hWY,hW0,hW,hWM,hWR⟩:=wwGlobal_density_window N Y hYN hγ hγ1 (fun T hT=>(hI T hT).2)
  let m:=N-n
  have hNm:n+m=N:=by omega
  have hD:delta N ≤ delta n:=by rw [←hNm];exact delta_add_le_left _ _
  have hUpper:=hRel a (delta n) hD
  rw [←hW] at hUpper
  have hRadius:=wwGlobal_density_window_radius hδ hδ1 hη hγ hGap hC (delta_pos n) (delta_le_one n) hY0 hUpper hWM hSmall
  have hP':inBox (n+m) p:=by rw [hNm];exact hp
  have hI':∀T ∈ W,incidence (delta (n+m)) 4 p T:=by
    rw [hNm];exact fun T hT=>(hI T (hWY hT)).1
  have hWind:∀T ∈ W,|gridX (delta (n+m)) T-a| ≤ delta n:=by
    rw [hNm,hW];exact fun T hT=>(Finset.mem_filter.mp hT).2
  obtain ⟨Q,hQ,V,hVW,hV,hVcard,hV0⟩:=wwCFJLZ_choose_parent n m p hP' W hW0 a hI' hWind
  have hSub:V⊆tubeFiber m U Q:=by
    intro T hT
    have hT':T ∈ W.filter (fun T=>coarseLabel m T=Q):=by rw [←hV];exact hT
    exact Finset.mem_filter.mpr ⟨hYU (hWY (hVW hT)),(Finset.mem_filter.mp hT').2⟩
  have hQ':Q ∈ U.image (coarseLabel m):=Finset.image_subset_image ((hWY.trans hYU)) hQ
  have hQs:|gridX (delta n) Q| ≤ 1:=by
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hQ
    apply coarse_slope_general n m
    rw [hNm];exact (hI T (hWY hT)).2
  refine ⟨⟨n,hn,hRadius,Q,hQ',hQs,V,hSub,⟨?_,(Finset.card_le_card (hVW.trans hWY)).trans hJ⟩,
    (fun T hT => (hI T (hWY (hVW hT))).1),?_,?_⟩⟩
  · have H:=mul_le_mul_of_nonneg_right hY (Real.rpow_nonneg (delta_pos n).le γ)
    linarith [H,hWM,hVcard]
  · intro b r hr
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hVW.trans hWY)) : (_:ℝ) ≤ _).trans (hAbs b r hr)
  · intro b r hr
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hVW) : (_:ℝ) ≤ _).trans ((hWR b r hr).trans (by
      calc
        _ ≤ 4*(r/delta n)^γ*(65*V.card):=mul_le_mul_of_nonneg_left hVcard (mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg ((delta_pos N).le.trans hr) (delta_pos n).le) _))
        _=_:=by ring))

end
end R532.OS29
