module
public import R532.ActualWWCoarseShadeCounting

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3500000

def WWUniformGridShade.coarseCard {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D)(b:ℕ):ℕ:=wwLeafProduct H.g N / wwLeafProduct H.g (N-b)

theorem WWUniformGridShade.coarse_card {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N):
    (wwNodeSet (2^m) (H.S p) (N-b)).card=H.coarseCard b :=by
  have hFull:=ww_actual_grid_seed_full_card (H.S_pos p hp) (H.S_box p hp) (H.S_profile p hp)
  let U:=wwNodeSet (2^m) (H.S p) (N-b)
  let K:=wwLeafProduct H.g (N-b)
  have hK:0 < K:=wwLeafProduct_pos _ _
  have hFib:∀q∈U,((H.S p).filter (fun i=>i/(2^m)^(N-b)=q)).card=K:=
    wwProfileLeafCard (H.S_profile p hp) _ (Nat.sub_le _ _)
  have hCard:(H.S p).card=U.card*K:=by
    rw[Finset.card_eq_sum_card_image (fun i:ℕ=>i/(2^m)^(N-b))]
    exact Finset.sum_const_nat hFib
  change U.card=wwLeafProduct H.g N / K
  rw[←hFull,hCard,Nat.mul_div_cancel _ hK]

theorem WWUniformGridShade.coarse_mass {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N):
    wwLeafProduct H.g N=H.coarseCard b*wwLeafProduct H.g (N-b):=by
  obtain ⟨p,hp⟩:=H.P_pos
  have hFull:=ww_actual_grid_seed_full_card (H.S_pos p hp) (H.S_box p hp) (H.S_profile p hp)
  have hFib:∀q∈wwNodeSet (2^m) (H.S p) (N-b),
      ((H.S p).filter (fun i=>i/(2^m)^(N-b)=q)).card=wwLeafProduct H.g (N-b):=
    wwProfileLeafCard (H.S_profile p hp) _ (Nat.sub_le _ _)
  rw[←hFull,Finset.card_eq_sum_card_image (fun i:ℕ=>i/(2^m)^(N-b))]
  change (∑q∈wwNodeSet (2^m) (H.S p) (N-b),((H.S p).filter (fun i=>i/(2^m)^(N-b)=q)).card)=_
  rw[Finset.sum_const_nat hFib]
  rw[←H.coarse_card hp hb]

theorem WWUniformGridShade.coarse_pos {m N M:ℕ}{s A C:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N):0 < H.coarseCard b:=by
  obtain ⟨p,hp⟩:=H.P_pos
  rw[←H.coarse_card hp hb]
  exact Finset.card_pos.mpr ((H.S_pos p hp).image _)

end
end R532.OS29
