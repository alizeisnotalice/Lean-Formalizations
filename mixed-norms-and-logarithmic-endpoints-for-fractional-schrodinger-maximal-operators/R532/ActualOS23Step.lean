module
public import R532.ActualOS23BalancedState

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open R532.OS23
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3500000

/-- One actual coarse step with a retained local block. The original
fine point set is first restricted to rich fibres, and the coarse tube
rows are balanced at the fixed ancestor depth m. -/
theorem os23_balanced_step {n m J:ℕ}{s t R K:ℝ}
    (hm : m ≤ n) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hR : 0 < R) (hK : 4 ≤ K) (hJ : (2*J+1:ℝ) ≤ K)
    (S:OS23BalancedState (n+m) m s t R)(hU:S.D.U.card≤2^J)(hP:S.D.P.card≤2^J):
    ∃ T:OS23BalancedState n m s t R,
      T.A=S.A*K^12 ∧ T.C=S.C+4 ∧ T.Loss=2*R*S.Loss*K^9 ∧
      T.D.U.card≤S.D.U.card ∧ T.D.P.card≤S.D.P.card ∧
      (S.N:ℝ)/K^18≤T.N ∧
      ∃ M:ℕ,0<M ∧ ∃ D:NiceConfig m s (S.A*K^21) (S.C+2) M,
      regularCover m t R D.P ∧ (delta m)^(-t)/(2*R*S.Loss*K^15)≤D.P.card ∧
      T.ratio*((D.U.card:ℝ)/M)≤K^21*S.ratio ∧
      ∃ I:Finset ℤ,I.Nonempty∧I.card=T.N ∧
       (∀z∈I,|os23SlopeReal m z|≤1)∧lineNC (delta m) s (2^s*T.A) (I.image (os23SlopeReal m))∧
       (∀p∈D.P,(D.rows p).image Prod.fst⊆I)∧
       (∀p∈D.P,(S.N:ℝ)/K^18≤((D.rows p).image Prod.fst).card):=by
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hK3:4≤K^3:=hK.trans (by nlinarith [mul_nonneg hKp.le (show 0≤K^2-1 by nlinarith)])
  have hJ':(J+1:ℝ)≤K^3:= (show (J+1:ℝ)≤K by nlinarith [Nat.cast_nonneg (α:=ℝ) J]).trans (by nlinarith [mul_nonneg hKp.le (show 0≤K^2-1 by nlinarith)])
  have hM:0<S.H*S.N:=Nat.mul_pos S.H_pos S.N_pos
  obtain ⟨D',hDU,hDR,hDP,hQmass,hReg,hFmass⟩:=os23_regular_rich_config hR S.Loss_pos S.D S.reg S.mass
  have hU':D'.U.card≤2^J:=by rwa [hDU]
  have hP':D'.P.card≤2^J:=(Finset.card_le_card hDP).trans hP
  obtain ⟨B,H,N,hH,hN,hMN,hBalanced⟩:=os23_balanced_coarse n m J (S.H*S.N) hs hs1 S.A_ge S.C_ge hK hJ hM D' hP' hU' (os23Ancestor n m)
  have hBcoarse:regularCover n t R B.Q:=regular_cover_subset B.Q_sub (regular_cover_coarse hReg)
  have hBmp:(delta n)^(-t)/(2*R*S.Loss*K^9)≤B.Q.card:=by
    have hh:=hQmass.trans B.Q_mass
    rw [show (K^3)^3=K^9 by ring] at hh
    apply (div_le_iff₀ (by positivity [S.Loss_pos])).2
    have h:= (div_le_iff₀ (by positivity [S.Loss_pos] : 0<2*R*S.Loss)).1 hh
    exact h.trans_eq (by ring)
  let E:NiceConfig n s (S.A*(K^3)^4) (S.C+4) (H*N):={
    P:=B.coarseNice.P,U:=B.coarseNice.U,rows:=B.coarseNice.rows,P_pos:=B.coarseNice.P_pos,
    P_box:=B.coarseNice.P_box,row_sub:=B.coarseNice.row_sub,row_card:=fun p hp=>(B.coarseNice.row_card p hp).trans hMN,
    row_nc:=B.coarseNice.row_nc,row_inc:=B.coarseNice.row_inc}
  let T:OS23BalancedState n m s t R:={
    A:=S.A*(K^3)^4,C:=S.C+4,Loss:=2*R*S.Loss*K^9,H:=H,N:=N,
    D:=E,
    A_ge:=one_le_mul_of_one_le_of_one_le S.A_ge (one_le_pow₀ (one_le_pow₀ hK1)),
    C_ge:=by linarith [S.C_ge],
    Loss_pos:=by positivity [S.Loss_pos],H_pos:=hH,N_pos:=hN,
    reg:=hBcoarse,
    mass:=hBmp,
    image_card:=fun q hq=>(hBalanced q hq).1,
    fibre_card:=fun q hq=>(hBalanced q hq).2}
  obtain ⟨q,hq⟩:=B.Q_pos
  obtain ⟨L⟩:=actual_local_scale hs hs1 S.A_ge hK3 hJ' hM D' hU' B q hq
  have hLreg:regularCover m t R L.Local.P:=by
    rw [L.local_points]
    exact regular_cover_local hReg (L.P_sub.trans (B.Good_sub q hq))
  have hLm:(delta m)^(-t)/(2*R*S.Loss*K^15)≤L.Local.P.card:=by
    rw [L.local_points,Finset.card_image_of_injOn (fun p hp r hr he=>localLabel_injective
      (((Finset.mem_filter.mp (B.Good_sub q hq (L.P_sub hp))).2).trans
       ((Finset.mem_filter.mp (B.Good_sub q hq (L.P_sub hr))).2).symm) he)]
    have hh:=(hFmass q (B.Q_sub hq)).trans L.P_mass
    rw [show (K^3)^5=K^15 by ring] at hh
    apply (div_le_iff₀ (by positivity [S.Loss_pos])).2
    have h:= (div_le_iff₀ (by positivity [S.Loss_pos] : 0<2*R*S.Loss)).1 hh
    exact h.trans_eq (by ring)
  let I:=(B.V q).image (os23Ancestor n m)
  have hIc:I.card=N:=(hBalanced q hq).1
  have hIp:I.Nonempty:=Finset.card_pos.mp (by rw [hIc];exact hN)
  have hIbox:∀z∈I,|os23SlopeReal m z|≤1:=by
    intro z hz
    obtain ⟨X,hX,rfl⟩:=Finset.mem_image.mp hz
    exact os23_ancestor_range hm (B.V_inc q hq X hX).2
  have hInc:lineNC (delta m) s (2^s*T.A) (I.image (os23SlopeReal m)):=
    os23_ancestor_direction_nc hm hs (by positivity [show 0≤S.A by linarith [S.A_ge]]) (B.V q) H hH (B.V_nc q hq) (hBalanced q hq).2
  have hLsub:∀p∈L.Local.P,(L.Local.rows p).image Prod.fst⊆I:=by
    intro p hp
    rw [L.local_points] at hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    rw [L.local_rows x hx,Finset.image_image]
    intro z hz
    obtain ⟨X,hX,he⟩:=Finset.mem_image.mp hz
    have hh:os23Ancestor n m (coarseLabel m X)=z:=(os23_ancestor_compose hm X).trans ((os23_local_slope q X).symm.trans he)
    exact Finset.mem_image.mpr ⟨coarseLabel m X,(Finset.mem_filter.mp (L.fine_sub x hx hX)).2,hh⟩
  have hLlow:∀p∈L.Local.P,(S.N:ℝ)/K^18≤((L.Local.rows p).image Prod.fst).card:=by
    have hh:=os23_ancestor_local_bounds hm hK3 hM B S.H S.N N S.H_pos S.N_pos rfl
      (fun p hp z hz=>by rw [hDR] at hz ⊢;exact S.fibre_card p (hDP hp) z hz) (fun q hq=>(hBalanced q hq).1) q hq L
    intro p hp
    simpa only [show (K^3)^6=K^18 by ring] using (hh p hp).1
  have hNlow:(S.N:ℝ)/K^18≤T.N:=by
    obtain ⟨p,hp⟩:=L.Local.P_pos
    have hh:(((L.Local.rows p).image Prod.fst).card:ℝ)≤I.card:=by exact_mod_cast Finset.card_le_card (hLsub p hp)
    simpa [T,hIc] using (hLlow p hp).trans hh
  have hRatio:=actual_scale_ratio hK3 hM B q hq L
  have hUcount:T.D.U.card≤S.D.U.card:=by
    have hSub:B.coarseNice.U⊆D'.U.image (coarseLabel m):=by
      intro X hX
      obtain ⟨x,hx,hXt⟩:=Finset.mem_biUnion.mp hX
      exact B.V_sub x hx hXt
    have hh: B.coarseNice.U.card≤D'.U.card:=(Finset.card_le_card hSub).trans Finset.card_image_le
    simpa [T,E,hDU] using hh
  have hPcount:T.D.P.card≤S.D.P.card:=by
    have hh:B.Q.card≤D'.P.card:=(Finset.card_le_card B.Q_sub).trans Finset.card_image_le
    simpa [T,E,ScaleCoarseData.coarseNice] using hh.trans (Finset.card_le_card hDP)
  refine ⟨T,by dsimp [T];ring,rfl,rfl,hUcount,hPcount,hNlow,L.Ml,L.Ml_pos,?_⟩
  have hEq:S.A*(K^3)^7=S.A*K^21:=by ring
  let F:NiceConfig m s (S.A*K^21) (S.C+2) L.Ml:={
    P:=L.Local.P,U:=L.Local.U,rows:=L.Local.rows,P_pos:=L.Local.P_pos,P_box:=L.Local.P_box,row_sub:=L.Local.row_sub,
    row_card:=L.Local.row_card,row_nc:=fun p hp=>hEq ▸ L.Local.row_nc p hp,row_inc:=L.Local.row_inc}
  refine ⟨F,by simpa [F] using hLreg,by simpa [F] using hLm,?_,I,hIp,by simpa [T] using hIc,hIbox,hInc,by simpa [F] using hLsub,by simpa [F] using hLlow⟩
  change ((B.coarseNice.U.card:ℝ)/(H*N:ℕ))*((L.Local.U.card:ℝ)/L.Ml)≤K^21*S.ratio
  have heM:((H*N:ℕ):ℝ)=(B.Mc:ℝ):=by exact_mod_cast hMN.symm
  rw [heM]
  simpa [OS23BalancedState.ratio,hDU,show (K^3)^7=K^21 by ring] using hRatio

end
end R532.OS29
