module
public import R532.ActualOS23ScaleFromCoarse
public import R532.ActualRWBranchADRegular

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1700000

def os23Ancestor (n k:ℕ)(T:TubeLabel):ℤ:=(coarseLabel (n-k) T).1

theorem os23_coarse_compose (n m:ℕ)(T:GridPoint):coarseLabel n (coarseLabel m T)=coarseLabel (m+n) T:=by
  have hp:=gridBase_pos m
  have hq:=gridBase_pos n
  unfold coarseLabel
  rw [gridBase_add]
  congr 1 <;> rw [Int.ediv_ediv_of_nonneg hp.le]

theorem os23_ancestor_compose {n k m:ℕ}(hk:k≤n)(T:TubeLabel):
    os23Ancestor n k (coarseLabel m T)=os23Ancestor (n+m) k T:=by
  unfold os23Ancestor
  rw [os23_coarse_compose,show m+(n-k)=n+m-k by omega]

theorem os23_local_slope {n m:ℕ}(q:GridPoint)(T:TubeLabel):
    (localTube n m q T).1=os23Ancestor (n+m) m T:=by
  unfold localTube os23Ancestor
  rw [show n+m-m=n by omega]

theorem os23_image_mass {α β:Type*}[DecidableEq α][DecidableEq β]
    (R F:Finset α)(f:α→β)(H:ℕ)(hF:F⊆R)
    (hH:∀y∈R.image f,(R.filter fun x=>f x=y).card≤H):
    F.card≤H*(F.image f).card:=by
  rw [Finset.card_eq_sum_card_image f F]
  calc
    _ ≤ ∑_y∈F.image f,H:=Finset.sum_le_sum fun y hy=>
      (Finset.card_le_card (Finset.filter_subset_filter _ hF)).trans
      (hH y (Finset.image_subset_image hF hy))
    _ = _:=by simp [Nat.mul_comm]

/-- In a genuine two-scale decomposition the local slopes are the initial
fixed-scale ancestors of the retained fine rows. Lower/upper counts
follow from actual uniform multiplicity, not a conjectural slope law. -/
theorem os23_ancestor_local_bounds {n m M:ℕ}{s A C K:ℝ}
    (hm:m≤n)(_hK:4≤K)(_hM:0<M){D:NiceConfig (n+m) s A C M}
    (B:ScaleCoarseData (K:=K) D)(H N N':ℕ)(hH:0<H)(_hN:0<N)(hMN:M=H*N)
    (hBefore:∀p∈D.P,∀z∈(D.rows p).image (os23Ancestor (n+m) m),
      ((D.rows p).filter fun T=>os23Ancestor (n+m) m T=z).card=H)
    (hAfter:∀q∈B.Q,((B.V q).image (os23Ancestor n m)).card=N')
    (q:GridPoint)(hq:q∈B.Q)(L:ScaleLocalData B q):
    ∀p∈L.Local.P,
      (N:ℝ)/K^6≤((L.Local.rows p).image Prod.fst).card ∧
      ((L.Local.rows p).image Prod.fst).card≤N':=by
  intro p hp
  rw [L.local_points] at hp
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  rw [L.local_rows x hx,Finset.image_image]
  have he:(Prod.fst ∘ localTube n m q)=os23Ancestor (n+m) m:=by
    funext T;exact os23_local_slope q T
  rw [he]
  have hxD:x∈D.P:=(Finset.mem_filter.mp (B.Good_sub q hq (L.P_sub hx))).1
  have hF:(L.fine x)⊆D.rows x:=(L.fine_sub x hx).trans (Finset.filter_subset _ _)
  have hMass:=os23_image_mass (D.rows x) (L.fine x) (os23Ancestor (n+m) m) H hF
    (fun z hz=>(hBefore x hxD z hz).le)
  have hH':0<(H:ℝ):=by exact_mod_cast hH
  have hMl:=L.fine_mass x hx
  have hM':(M:ℝ)=(H:ℝ)*N:=by exact_mod_cast hMN
  refine ⟨?_,?_⟩
  · have hc:((L.fine x).card:ℝ)≤(H:ℝ)*((L.fine x).image (os23Ancestor (n+m) m)).card:=by exact_mod_cast hMass
    rw [hM',mul_div_assoc] at hMl
    exact (mul_le_mul_iff_of_pos_left hH').1 (hMl.trans hc)
  · rw [←hAfter q hq]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
    rw [←os23_ancestor_compose hm T]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp (L.fine_sub x hx hT)).2

end
end R532.OS29
