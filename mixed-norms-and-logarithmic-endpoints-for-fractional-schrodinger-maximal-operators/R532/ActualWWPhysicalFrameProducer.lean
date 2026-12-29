module
public import R532.ActualWWGlobalCSelection
public import R532.ActualWWStepOneLift

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Actual physical bucket selection, followed by common equal chart
fibers and actual local frames. The mass and local row count are
literal outputs of the earlier reference profile and lifted rows. -/
theorem ww_actual_stepOne_frame {m N M:ℕ}{s A C u A₀ K₀ L:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N)(hm:3 ≤ m)
    (hC:0 ≤ C)(hu:0 ≤ u)(hu1:u ≤ 1)(hA:1 ≤ A₀)(hK:0 < K₀)(hL:1 ≤ L)
    (hScale:C*delta (m*(N-b)) ≤ 1)
    (hK':K₀=(wwLeafProduct H.g (N-b):ℝ))
    (hLocal:∀p∈H.P,∀q∈wwNodeSet (2^m) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=q)
      (R.card:ℝ)=K₀∧
      ∀a r:ℝ,delta (m*N) ≤ r → r ≤ delta (m*b) → 
        ((R.filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ A₀*(r/delta (m*b))^u*R.card)
    (Y:GridPoint → Finset TubeLabel)(hY:∀p∈H.P,Y p⊆H.rows p)
    (hBucket:∀p∈H.P,∀T∈Y p,K₀ ≤ L*(((Y p).filter (fun U=>(coarseLabel (m*(N-b)) U).1=(coarseLabel (m*(N-b)) T).1)).card:ℝ)):
    let n:=m*(N-b)
    let l:=m*b
    let J:=L*(2*C+9)
    ∃k:ℕ,0 < k ∧ K₀ ≤ J*k∧(k:ℝ) ≤ K₀∧
      ∃Y':GridPoint → Finset TubeLabel, (∀p∈H.P,Y' p⊆Y p)∧
      ∃G:WWGlobalCellFrame l n m (N-b+1) k H.P Y' u (A₀*J*(2:ℝ)^m) C,
      (∑p∈H.P,((Y p).card:ℝ)) ≤ 
      (2*C+9)*J*(2*((Nat.log 2 H.P.card:ℝ)+1)*(2*(2*m+1):ℝ)^(N-b+1))*
        ∑p∈H.P,((G.Z p).card:ℝ):=by
  classical
  intro n l J
  have hTot:m*N=l+n:=by dsimp[l,n];rw[←Nat.mul_add];congr;omega
  have hL0:0 < L:=zero_lt_one.trans_le hL
  have hJ:1 ≤ J:=by dsimp[J];nlinarith [mul_nonneg (sub_nonneg.mpr hL) hC]
  have hJp:0 < J:=zero_lt_one.trans_le hJ
  have hInc:∀p∈H.P,∀T∈Y p,incidence (delta (m*N)) C p T∧|gridX (delta (m*N)) T| ≤ 1:=by
    intro p hp T hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp (hY p hp hT)
    exact D.row_inc p (H.P_sub hp) (H.F p i) (H.F_mem p hp i hi)
  have hEx:∀p:H.P,∃V⊆Y p.val,(Y p.val).card ≤ (2*C+9)*V.card∧
      ∀T∈V,K₀ ≤ J*(((V.filter (fun U=>coarseLabel n U=coarseLabel n T)).card:ℝ)):=by
    intro p
    exact ww_actual_physical_bucket_selection l n hC hK hL0.le p.val
      (by rw[←hTot];exact D.P_box p.val (H.P_sub p.property))
      (Y p.val) (by rw[←hTot];exact hInc p.val p.property) (hBucket p.val p.property)
  let Y':=fun p=>if hp:p∈H.P then (hEx ⟨p,hp⟩).choose else ∅
  have hY':∀p∈H.P,Y' p⊆Y p ∧ ((Y p).card:ℝ) ≤ (2*C+9)*(Y' p).card∧
      ∀T∈Y' p,K₀ ≤ J*(((Y' p).filter (fun U=>coarseLabel n U=coarseLabel n T)).card:ℝ):=by
    intro p hp;dsimp[Y'];rw[dif_pos hp];exact (hEx ⟨p,hp⟩).choose_spec
  let k:=⌈K₀/J⌉₊
  have hk:0 < k:=Nat.ceil_pos.mpr (div_pos hK hJp)
  have hKR:K₀ ≤ J*k:=(by exact (by simpa[mul_comm] using (div_le_iff₀ hJp).mp (Nat.le_ceil (K₀/J))))
  have hkK:(k:ℝ) ≤ K₀:=by
    rw[hK']
    exact_mod_cast Nat.ceil_le.mpr (show K₀/J ≤ (wwLeafProduct H.g (N-b):ℝ) from (div_le_self hK.le hJ).trans_eq hK')
  have hSize:∀Q∈wwPhysicalCells n H.P Y',∀p∈wwPhysicalCellPoints n H.P Y' Q,
      k ≤ (wwPhysicalCellRow n Y' Q p).card ∧ ((wwPhysicalCellRow n Y' Q p).card:ℝ) ≤ J*k:=by
    intro Q hQ p hp
    obtain ⟨hp',hV⟩:=Finset.mem_filter.mp hp
    obtain ⟨T,hT⟩:=hV
    have hT':T∈Y' p∧coarseLabel n T=Q:=Finset.mem_filter.mp hT
    have hTZ:= (hY' p hp').2.2 T hT'.1
    rw[hT'.2] at hTZ
    have hT0:T∈H.rows p:=hY p hp' ((hY' p hp').1 hT'.1)
    have hFull:= (ww_actual_coarse_shade_profile H hp' hb (coarseLabel n) (fun _ _=>rfl)).2 (coarseLabel n T) (Finset.mem_image_of_mem _ hT0)
    have hSub:wwPhysicalCellRow n Y' Q p⊆(H.rows p).filter (fun T' => (coarseLabel n T').1=(coarseLabel n T).1):=by
      intro T' hTT'
      obtain ⟨hTY,hTQ⟩:=Finset.mem_filter.mp hTT'
      exact Finset.mem_filter.mpr ⟨hY p hp' ((hY' p hp').1 hTY),congrArg Prod.fst (hTQ.trans hT'.2.symm)⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hJp).mpr (by simpa[wwPhysicalCellRow,mul_comm] using hTZ)),(by
      rw[hK'];exact_mod_cast (Finset.card_le_card hSub).trans_eq hFull : ((wwPhysicalCellRow n Y' Q p).card:ℝ) ≤ K₀).trans hKR⟩
  obtain ⟨G,hG⟩:=ww_actual_global_cell_frame l n m (N-b+1) k hm hk H.P Y' hC (zero_le_one.trans hJ) hScale
    (fun p hp=>by rw[←hTot];exact D.P_box p (H.P_sub hp)) (fun p hp T hT=>by rw[←hTot];exact (hInc p hp T ((hY' p hp).1 hT)).1)
    hSize (by
      intro Q hQ p hp S hS hCard
      have hp':p∈H.P:=(Finset.mem_filter.mp hp).1
      have hVS:S⊆H.rows p:=fun T hT=>hY p hp' ((hY' p hp').1 (Finset.mem_filter.mp (hS hT)).1)
      have hSQ:∀T∈S,coarseLabel n T=Q:=fun T hT=>(Finset.mem_filter.mp (hS hT)).2
      apply ww_actual_local_shade_projection H hp' hb m hm hu hu1 hA hJ Q S (Finset.card_pos.mp (hCard.symm ▸ hk))
        hVS hSQ (hLocal p hp')
      rw[hCard];exact hKR)
  refine ⟨k,hk,hKR,hkK,Y',fun p hp=>(hY' p hp).1,G,?_⟩
  calc
    _ ≤ ∑p∈H.P,(2*C+9)*(Y' p).card:=Finset.sum_le_sum (fun p hp=>(hY' p hp).2.1)
    _ ≤ _:=by
      rw[←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring)

end
end R532.OS29
