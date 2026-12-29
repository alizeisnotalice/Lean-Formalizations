module
public import R532.ActualWWIncidenceRegularity
public import R532.ActualWWLocalProjectConfiguration

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

/-- Exact packets for the actual anisotropic rescaling of a narrow
line-parameter parent. Every retained coarse label represents the
same number of original fine labels in its row, with the same
fixed affine map for all original points. The new degree and
incidence mass are explicitly retained. -/
theorem ww_actual_local_packets (n m:ℕ)(q:GridPoint){s A C:ℝ}{M:ℕ}(hM:0 < M)
    (D:NiceConfig (n+m) s A C M)(hP:∀p∈D.P,coarseLabel m p=q):
    ∃Q⊆D.P,∃W:GridPoint → Finset TubeLabel,∃S:GridPoint → Finset TubeLabel,∃μ k:ℕ,
      Q.Nonempty ∧ 0 < μ ∧ 0 < k ∧ D.P.card ≤ (Nat.log 2 M+1)*Q.card ∧ M ≤ 2*(Nat.log 2 M+1)*μ*k ∧ 
      (∀p∈Q,S p⊆D.rows p ∧ W p=(S p).image (localTube n m q) ∧ (W p).card=k ∧ 
        ∀z∈W p,((S p).filter (fun t=>localTube n m q t=z)).card=μ) ∧ 
      ∃D':NiceConfig m 0 1 (C+2) k,D'.P=Q.image (localLabel m) ∧ D'.P.card=Q.card ∧ 
        D'.U=Q.biUnion W ∧ (∀p∈Q,D'.rows (localLabel m p)=W p) ∧ 
        μ*D'.U.card ≤ D.U.card:=by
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
  have hOrigInv:∀p∈Q,orig (localLabel m p)=p:=by
    intro p hp
    have h:=hOrig (localLabel m p) (Finset.mem_image_of_mem _ hp)
    exact hQInj h.1 hp h.2
  let V:=fun p=>W (orig p)
  let D':NiceConfig m 0 1 (C+2) k:=
    { P:=P'
      U:=U'
      rows:=V
      P_pos:=hQN.image _
      P_box:=by
        intro p hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp;exact localLabel_box m r
      row_sub:=by intro p hp z hz;exact Finset.mem_biUnion.mpr ⟨orig p,(hOrig p hp).1,hz⟩
      row_card:=fun p hp=>(hRows (orig p) (hOrig p hp).1).2.2.1
      row_nc:=by
        intro p hp u r hr
        rw [Real.rpow_zero,one_mul,one_mul]
        exact_mod_cast Finset.card_filter_le _ _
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
  refine ⟨Q,hQ,W,S,μ,k,hQN,hμ,hk,hQP,hRet,hRows,D',rfl,Finset.card_image_of_injOn hQInj,rfl,?_,?_⟩
  · intro p hp
    change W (orig (localLabel m p))=W p
    rw [hOrigInv p hp]
  · exact (Nat.mul_comm _ _).le.trans hUCard

end
end R532.OS29
