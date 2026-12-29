module
public import R532.OS29.ScaleLocal

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

def ScaleCoarseData.coarseNice {n m M:ℕ}{s A C K:ℝ}{D:NiceConfig (n+m) s A C M}
    (B:ScaleCoarseData (K:=K) D):NiceConfig n s (A*K^4) (C+4) B.Mc:=
  { P:=B.Q,U:=B.Q.biUnion B.V,rows:=B.V,P_pos:=B.Q_pos,
    P_box:=fun q hq=>by obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (B.Q_sub hq); exact coarseLabel_box_general n m (D.P_box p hp),
    row_sub:=fun q hq T hT=>Finset.mem_biUnion.mpr ⟨q,hq,hT⟩,
    row_card:=B.V_card,row_nc:=B.V_nc,row_inc:=B.V_inc }

theorem coarse_union_fiber_lower {n m M:ℕ}{s A C K:ℝ}{D:NiceConfig (n+m) s A C M}
    (B:ScaleCoarseData (K:=K) D):
    (B.coarseNice.U.card:ℝ)*B.N≤D.U.card:=by
  let V:=B.coarseNice.U
  have hV:V⊆D.U.image (coarseLabel m):=by
    intro T hT; obtain ⟨q,hq,hT⟩:=Finset.mem_biUnion.mp hT; exact B.V_sub q hq hT
  have hh: (V.card:ℝ)*B.N≤∑T∈V,((tubeFiber m D.U T).card:ℝ):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=V) (f:=fun _=>(B.N:ℝ)) (g:=fun T=>((tubeFiber m D.U T).card:ℝ))
      (fun T hT=>by obtain ⟨q,hq,hT⟩:=Finset.mem_biUnion.mp hT; exact_mod_cast (B.V_weight q hq T hT).1)
  exact hh.trans (by exact_mod_cast tubeFiber_count_sum m D.U V hV)

theorem local_pool_upper {n m M:ℕ}{s A C K:ℝ}{D:NiceConfig (n+m) s A C M}
    (B:ScaleCoarseData (K:=K) D)(q:GridPoint)(hq:q∈B.Q):
    ((localCoarsePool m D.U (B.V q)).card:ℝ)≤2*(B.N:ℝ)*B.Mc:=by
  have he:((localCoarsePool m D.U (B.V q)).card:ℝ)=∑T∈B.V q,((tubeFiber m D.U T).card:ℝ):=by
    exact_mod_cast localCoarsePool_count m D.U (B.V q) (B.V_sub q hq)
  rw [he]
  calc
    _ ≤ ∑_T∈B.V q,(2*(B.N:ℝ)):=Finset.sum_le_sum fun T hT=>by exact_mod_cast (B.V_weight q hq T hT).2.le
    _ = _:=by rw [Finset.sum_const,nsmul_eq_mul,B.V_card q hq]; ring

/-- The actual product inequality (5.3); all three tube unions are
actual finite tube sets, and both row normalizations are exact. -/
theorem actual_scale_ratio {n m M:ℕ}{s A C K:ℝ}(hK:4≤K)(hM:0<M)
    {D:NiceConfig (n+m) s A C M}(B:ScaleCoarseData (K:=K) D)
    (q:GridPoint)(hq:q∈B.Q)(L:ScaleLocalData B q):
    ((B.coarseNice.U.card:ℝ)/B.Mc)*(L.Local.U.card/L.Ml)≤K^7*((D.U.card:ℝ)/M):=by
  have hMc:0<(B.Mc:ℝ):=by exact_mod_cast B.Mc_pos
  have hMl:0<(L.Ml:ℝ):=by exact_mod_cast L.Ml_pos
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hKp:0<K:=by linarith
  have hRatio:=L.local_ratio.trans (mul_le_mul_of_nonneg_left (local_pool_upper B q hq) (by positivity : 0≤K^6*(L.Ml:ℝ)))
  have hGlobal:=coarse_union_fiber_lower B
  have hh:(B.coarseNice.U.card:ℝ)*(L.Local.U.card:ℝ)*M≤K^7*L.Ml*B.Mc*D.U.card:=by
    calc
      _ = (B.coarseNice.U.card:ℝ)*((L.Local.U.card:ℝ)*M):=by ring
      _ ≤ (B.coarseNice.U.card:ℝ)*(K^6*L.Ml*(2*(B.N:ℝ)*B.Mc)):=mul_le_mul_of_nonneg_left hRatio (by positivity)
      _ = 2*K^6*L.Ml*B.Mc*((B.coarseNice.U.card:ℝ)*B.N):=by ring
      _ ≤ 2*K^6*L.Ml*B.Mc*D.U.card:=mul_le_mul_of_nonneg_left hGlobal (by positivity)
      _ ≤ K*K^6*L.Ml*B.Mc*D.U.card:=by gcongr; linarith
      _ = _:=by ring
  have hp:0<(B.Mc:ℝ)*(L.Ml:ℝ)*M:=by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    _ = (B.coarseNice.U.card:ℝ)*(L.Local.U.card:ℝ)*M:=by field_simp <;> ring
    _ ≤ _:=hh.trans_eq (by field_simp <;> ring)

/-- All refinements in Proposition 5.2 share one actual point family.
Local tube rows and refined fine tube rows have exactly the same local
ancestor slope labels, by construction of the actual fixed chart map. -/
structure ScaleDecomposition {n m M:ℕ}{s A C K:ℝ}(D:NiceConfig (n+m) s A C M) where
  coarse : ScaleCoarseData (K:=K) D
  locals : ∀q∈coarse.Q,ScaleLocalData coarse q
  fineP : Finset GridPoint
  fineRows : GridPoint→Finset TubeLabel
  fine_img : fineP.image (coarseLabel m)=coarse.Q
  fine_sub : fineP⊆D.P
  fiber_exact : ∀q∈coarse.Q,∀hq:q∈coarse.Q,pointFiber m fineP q=(locals q hq).P
  rows_exact : ∀p∈fineP,∀hq:coarseLabel m p∈coarse.Q,fineRows p=(locals (coarseLabel m p) hq).fine p
  row_sub : ∀p∈fineP,fineRows p⊆D.rows p
  row_mass : ∀p∈fineP,(M:ℝ)/K^6≤(fineRows p).card
  row_parent : ∀p∈fineP,(fineRows p).image (coarseLabel m)⊆coarse.V (coarseLabel m p)
  ratio : ∀q∈coarse.Q,∀hq:q∈coarse.Q,
    ((coarse.coarseNice.U.card:ℝ)/coarse.Mc)*(((locals q hq).Local.U.card:ℝ)/(locals q hq).Ml)≤
      K^7*((D.U.card:ℝ)/M)

theorem actual_OS29_Prop52 (n m J M:ℕ){s A C K:ℝ}
    (hs:0≤s)(hs1:s≤1)(hA:1≤A)(hC:0≤C)(hK:4≤K)(hKJ:(2*J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig (n+m) s A C M)(hPcard:D.P.card≤2^J)(hUcard:D.U.card≤2^J):
    Nonempty (ScaleDecomposition (K:=K) D):=by
  obtain ⟨B⟩:=actual_coarse_scale n m J M hs hs1 hA hC hK hKJ hM D hPcard hUcard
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
    row_mass:=hWmass,row_parent:=?_,ratio:=fun q hq hq'=>actual_scale_ratio hK hM B q hq' (L q hq') }⟩
  intro p hp T hT
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
  exact (Finset.mem_filter.mp (hWsub p hp ht)).2

end
end R532.OS29
