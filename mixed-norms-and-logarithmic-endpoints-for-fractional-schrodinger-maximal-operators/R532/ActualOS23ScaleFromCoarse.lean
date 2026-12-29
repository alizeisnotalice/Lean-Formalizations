module
public import R532.ActualOS23BalancedCoarse

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem os23_scale_from_coarse (n m J M:ℕ){s A C K:ℝ}
    (hs:0≤s)(hs1:s≤1)(hA:1≤A)(hC:0≤C)(hK:4≤K)(hKJ:(2*J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig (n+m) s A C M)(hPcard:D.P.card≤2^J)(hUcard:D.U.card≤2^J)
    (B:ScaleCoarseData (K:=K) D):
    ∃ E:ScaleDecomposition (K:=K) D,E.coarse=B:=by
  have hJ:(J+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  let L:=fun q hq=>Classical.choice (actual_local_scale hs hs1 hA hK hJ hM D hUcard B q hq)
  let F:=fun q:GridPoint=>if hq:q∈B.Q then (L q hq).P else ∅
  let P:=B.Q.biUnion F
  let W:=fun p:GridPoint=>if hq:coarseLabel m p∈B.Q then (L (coarseLabel m p) hq).fine p else ∅
  have hF:∀q∈B.Q,∀hq:q∈B.Q,F q=(L q hq).P:=by
    intro q hq hq'
    dsimp [F]; rw [dif_pos hq]
  have hpQ:∀q∈B.Q,∀p∈F q,p∈D.P∧coarseLabel m p=q:=by
    intro q hq p hp
    rw [hF q hq hq] at hp
    exact Finset.mem_filter.mp (B.Good_sub q hq ((L q hq).P_sub hp))
  have hPimg:P.image (coarseLabel m)=B.Q:=by
    ext q
    constructor
    · intro hq
      obtain ⟨p,hp,h⟩:=Finset.mem_image.mp hq
      obtain ⟨q',hq',hp'⟩:=Finset.mem_biUnion.mp hp
      rw [(hpQ q' hq' p hp').2] at h
      exact h ▸ hq'
    · intro hq
      obtain ⟨p,hp⟩:=(L q hq).P_pos
      have hpF:p∈F q:=by rw [hF q hq hq]; exact hp
      exact Finset.mem_image.mpr ⟨p,Finset.mem_biUnion.mpr ⟨q,hq,hpF⟩,(hpQ q hq p hpF).2⟩
  have hPsub:P⊆D.P:=by
    intro p hp; obtain ⟨q,hq,hp'⟩:=Finset.mem_biUnion.mp hp; exact (hpQ q hq p hp').1
  have hFiber:∀q∈B.Q,∀hq:q∈B.Q,pointFiber m P q=(L q hq).P:=by
    intro q hq hq'
    rw [←hF q hq hq']
    ext p
    constructor
    · intro hp
      obtain ⟨hp',hco⟩:=Finset.mem_filter.mp hp
      obtain ⟨q',hq',hpF⟩:=Finset.mem_biUnion.mp hp'
      have h:q'=q:=((hpQ q' hq' p hpF).2).symm.trans hco
      exact h ▸ hpF
    · intro hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨q,hq,hp⟩,(hpQ q hq p hp).2⟩
  have hW:∀p∈P,∀hq:coarseLabel m p∈B.Q,W p=(L (coarseLabel m p) hq).fine p:=by
    intro p hp hq; dsimp [W]; rw [dif_pos hq]
  have hWsub:∀p∈P,W p⊆restrictCoarse m (B.V (coarseLabel m p)) (D.rows p):=by
    intro p hp
    have hq:coarseLabel m p∈B.Q:=hPimg ▸ Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have hp':p∈(L (coarseLabel m p) hq).P:=by
      rw [←hFiber _ hq hq]
      exact Finset.mem_filter.mpr ⟨hp,rfl⟩
    rw [hW p hp hq]
    exact (L (coarseLabel m p) hq).fine_sub p hp'
  have hWmass:∀p∈P,(M:ℝ)/K^6≤(W p).card:=by
    intro p hp
    have hq:coarseLabel m p∈B.Q:=hPimg ▸ Finset.mem_image.mpr ⟨p,hp,rfl⟩
    have hp':p∈(L (coarseLabel m p) hq).P:=by rw [←hFiber _ hq hq]; exact Finset.mem_filter.mpr ⟨hp,rfl⟩
    rw [hW p hp hq]
    exact (L (coarseLabel m p) hq).fine_mass p hp'
  refine ⟨{
    coarse:=B,locals:=L,fineP:=P,fineRows:=W,
    fine_img:=hPimg,fine_sub:=hPsub,fiber_exact:=hFiber,rows_exact:=hW,
    row_sub:=fun p hp=>(hWsub p hp).trans (Finset.filter_subset _ _),
    row_mass:=hWmass,row_parent:=?_,ratio:=fun q hq hq'=>actual_scale_ratio hK hM B q hq' (L q hq') },rfl⟩
  intro p hp T hT
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
  exact (Finset.mem_filter.mp (hWsub p hp ht)).2

end
end R532.OS29
