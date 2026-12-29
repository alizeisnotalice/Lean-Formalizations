module
public import R532.ActualWWLocalProjectRow

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual affine local configuration from a fine line family through
one parent square. Distinct local tube labels are exact fibers of
the fixed affine rounding map; common multiplicities are genuinely
selected. This is the geometric core of WW Lemma 3.5. -/
theorem ww_actual_local_project_configuration (n m:ℕ)(q:GridPoint){s t A B C:ℝ}
    (hs:0 ≤ s)(hs1:s ≤ 1)(hA:0 ≤ A)(hB:0 ≤ B){M:ℕ}(hM:0 < M)
    (D:NiceConfig (n+m) s A C M)
    (hP:∀p∈D.P,coarseLabel m p=q)
    (hNC:pointNC (delta m) t B (D.P.image (localLabel m))):
    ∃k:ℕ,0 < k ∧ ∃D':NiceConfig m s (4*A*(Nat.log 2 M+1)) (C+2) k,
      pointNC (delta m) t (B*(Nat.log 2 M+1)) D'.P  ∧ 
      (D'.U.card:ℝ)/k ≤ 2*(Nat.log 2 M+1)*((D.U.card:ℝ)/M):=by
  let f:=localTube n m q
  obtain ⟨Q,hQ,W,S,μ,k,hQN,hμ,hk,hQP,hRet,hRows⟩:=ww_actual_uniform_projected_rows
    D.P D.P_pos D.rows f hM D.row_card
  let P':=Q.image (localLabel m)
  let U':=Q.biUnion W
  have hLocInj:Set.InjOn (localLabel m) (↑D.P:Set GridPoint):=by
    intro p hp r hr he
    exact localLabel_injective ((hP p hp).trans (hP r hr).symm) he
  have hQInj:Set.InjOn (localLabel m) (↑Q:Set GridPoint):=fun p hp r hr he=>hLocInj (hQ hp) (hQ hr) he
  let orig:=fun p:GridPoint=>if hp:p∈P' then (Finset.mem_image.mp hp).choose else 0
  have hOrig:∀p∈P',orig p∈Q ∧ localLabel m (orig p)=p:=by
    intro p hp;dsimp[orig];rw [dif_pos hp];exact (Finset.mem_image.mp hp).choose_spec
  let V:=fun p=>W (orig p)
  let D':NiceConfig m s (4*A*(Nat.log 2 M+1)) (C+2) k:=
    { P:=P'
      U:=U'
      rows:=V
      P_pos:=hQN.image _
      P_box:=by
        intro p hp
        obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp
        exact localLabel_box m r
      row_sub:=by
        intro p hp z hz
        exact Finset.mem_biUnion.mpr ⟨orig p,(hOrig p hp).1,hz⟩
      row_card:=fun p hp=>(hRows (orig p) (hOrig p hp).1).2.2.1
      row_nc:=by
        intro p hp
        let r:=orig p
        have hr: r∈Q:=(hOrig p hp).1
        change slopeNC (delta m) s (4*A*(Nat.log 2 M+1)) (W r)
        rw [(hRows r hr).2.1]
        apply ww_actual_local_project_row_NC (k:=k) n m q hs hs1 hA (D.rows r) (S r) (hRows r hr).1 (D.row_card r (hQ hr)) hμ
          (D.row_nc r (hQ hr))
        · rw [←(hRows r hr).2.1];exact (hRows r hr).2.2.1
        · rw [←(hRows r hr).2.1];exact (hRows r hr).2.2.2
        · exact hRet
      row_inc:=by
        intro p hp u hu
        let r:=orig p
        have hr:r∈Q:=(hOrig p hp).1
        have hu':u∈(S r).image f:=by rw [←(hRows r hr).2.1];exact hu
        obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hu'
        have H:=D.row_inc r (hQ hr) T ((hRows r hr).1 hT)
        have hI:=localTube_incidence n m H.1
        rw [hP r (hQ hr),(hOrig p hp).2] at hI
        exact ⟨hI,localTube_slope_bound n m q H.2⟩ }
  have hQuota:(D.P.image (localLabel m)).card ≤ (Nat.log 2 M+1)*P'.card:=by
    rw [Finset.card_image_of_injOn hLocInj,show P'.card=(Q.image (localLabel m)).card by rfl,Finset.card_image_of_injOn hQInj]
    exact hQP
  have hQuotaR:((D.P.image (localLabel m)).card:ℝ) ≤ ((Nat.log 2 M:ℝ)+1)*P'.card:=by exact_mod_cast hQuota
  have hPsub:P'⊆D.P.image (localLabel m):=Finset.image_subset_image hQ
  have hPNG:=pointNC_subset hPsub hB (fun r hr=>(delta_pos m).le.trans hr) hQuotaR hNC
  have hUsub:U'⊆D.U.image f:=by
    intro z hz
    obtain ⟨p,hp,hzW⟩:=Finset.mem_biUnion.mp hz
    rw [(hRows p hp).2.1] at hzW
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hzW
    exact Finset.mem_image.mpr ⟨T,D.row_sub p (hQ hp) ((hRows p hp).1 hT),rfl⟩
  have hUF:∀z∈U',μ ≤ (D.U.filter (fun T=>f T=z)).card:=by
    intro z hz
    obtain ⟨p,hp,hzW⟩:=Finset.mem_biUnion.mp hz
    have H:=(hRows p hp).2.2.2 z hzW
    rw [←H]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (fun T hT=>D.row_sub p (hQ hp) ((hRows p hp).1 hT)))
  have hUCard:U'.card*μ ≤ D.U.card:=by
    calc
      _=∑z∈U',μ:=by simp
      _ ≤ ∑z∈U',(D.U.filter (fun T=>f T=z)).card:=Finset.sum_le_sum hUF
      _ ≤ ∑z∈D.U.image f,(D.U.filter (fun T=>f T=z)).card:=
        Finset.sum_le_sum_of_subset_of_nonneg hUsub (fun z hz hz'=>Nat.zero_le _)
      _=_:=(Finset.card_eq_sum_card_image f D.U).symm
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  have hk0:0 < (k:ℝ):=by exact_mod_cast hk
  have hRetR:(M:ℝ) ≤ 2*((Nat.log 2 M:ℝ)+1)*(μ:ℝ)*k:=by exact_mod_cast hRet
  have hUR:(U'.card:ℝ)*μ ≤ D.U.card:=by exact_mod_cast hUCard
  refine ⟨k,hk,D',hPNG,?_⟩
  change (U'.card:ℝ)/k ≤ 2*((Nat.log 2 M:ℝ)+1)*(D.U.card/M)
  apply (div_le_iff₀ hk0).2
  apply (mul_le_mul_iff_of_pos_right hM0).1
  calc
    _ ≤ (U'.card:ℝ)*(2*((Nat.log 2 M:ℝ)+1)*(μ:ℝ)*k):=mul_le_mul_of_nonneg_left hRetR (Nat.cast_nonneg _)
    _=2*((Nat.log 2 M:ℝ)+1)*(U'.card*μ)*k:=by ring
    _ ≤ 2*((Nat.log 2 M:ℝ)+1)*D.U.card*k:=by gcongr
    _=_:=by field_simp [hM0.ne'] <;> ring

end
end R532.OS29
