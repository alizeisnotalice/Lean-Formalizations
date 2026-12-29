module
public import R532.ActualOS23BalancedRows
public import R532.ActualOS23CoarseRich

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Balanced refinement of the actual coarse rows, before choosing retained
fine point fibres. Every chosen ancestor has a common multiplicity. -/
theorem os23_balanced_coarse {β:Type*}[DecidableEq β]
    (n m J M:ℕ){s A C K:ℝ}
    (hs:0≤s)(hs1:s≤1)(hA:1≤A)(hC:0≤C)(hK:4≤K)(hKJ:(2*J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig (n+m) s A C M)(hPcard:D.P.card≤2^J)(hUcard:D.U.card≤2^J)
    (f:TubeLabel→β):
    ∃ B:ScaleCoarseData (K:=K^3) D, ∃ H N:ℕ,0<H∧0<N∧B.Mc=H*N ∧
      ∀q∈B.Q,((B.V q).image f).card=N∧
      ∀y∈(B.V q).image f,((B.V q).filter fun t=>f t=y).card=H:=by
  obtain ⟨B,hRich⟩:=actual_OS23_coarse_rich n m J M hs hs1 hA hC hK hKJ hM D hPcard hUcard
  have hMcp:0<(B.Mc:ℝ):=by exact_mod_cast B.Mc_pos
  have hK1:1≤K:=by linarith
  have hKp:0<K:=by linarith
  have hJ:(J+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  obtain ⟨q₀,hq₀⟩:=B.Q_pos
  have hMc:B.Mc≤2^J:=by
    rw [←B.V_card q₀ hq₀]
    exact (Finset.card_le_card (B.V_sub q₀ hq₀)).trans (Finset.card_image_le.trans hUcard)
  obtain ⟨Q,hQ,hQp,hQc,V,H,N,hHp,hNp,hVc,hV⟩:=os23_balance_rows B.Q B.Q_pos B.V f J B.Mc B.Mc_pos B.V_card hMc
  have hHN:0<((H*N:ℕ):ℝ):=by positivity
  have h8:8*(J+1:ℝ)≤K^3:=by
    calc
      _ ≤ 8*K:=by gcongr
      _ ≤ _:=by nlinarith [mul_nonneg (show 0≤K by positivity) (show 0≤K^2-8 by nlinarith)]
  have hRat:(B.Mc:ℝ)≤K^3*((H*N:ℕ):ℝ):=by
    have h : (B.Mc:ℝ)≤8*(J+1:ℝ)*((H*N:ℕ):ℝ):=by exact_mod_cast hVc
    exact h.trans (mul_le_mul_of_nonneg_right h8 hHN.le)
  have hQmass:((D.P.image (coarseLabel m)).card:ℝ)≤(K^3)^3*Q.card:=by
    calc
      _ ≤ K^3*B.Q.card:=B.Q_mass
      _ ≤ K^3*((J+1:ℝ)^2*Q.card):=by gcongr
      _ ≤ K^3*(K^2*Q.card):=by gcongr
      _ ≤ _:=by
        have h:K^5≤K^9:=pow_le_pow_right₀ hK1 (by norm_num)
        simpa [←mul_assoc,←pow_add,show (K^3)^3=K^9 by ring] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg Q.card)
  have hVsub:∀q∈Q,V q⊆D.U.image (coarseLabel m):=fun q hq=>(hV q hq).1.trans (B.V_sub q (hQ hq))
  have hVnc:∀q∈Q,slopeNC (delta n) s (A*(K^3)^4) (V q):=by
    intro q hq
    have hR:((B.V q).card:ℝ)≤K^3*(V q).card:=by rw [B.V_card q (hQ hq),(hV q hq).2.1];exact hRat
    have h:=slopeNC_subset (hV q hq).1 (show 0≤A*K^4 by positivity)
      (fun r hr=>(delta_pos n).le.trans hr) hR (B.V_nc q (hQ hq))
    apply slopeNC_enlarge (delta_pos n) _ h
    calc
      _ = A*K^7:=by ring
      _ ≤ A*K^12:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 (by norm_num)) (by positivity)
      _ = _:=by ring
  have hPow:16*K^5≤(K^3)^4:=by
    have hh:16≤K^2:=by nlinarith
    calc
      _ ≤ K^2*K^5:=mul_le_mul_of_nonneg_right hh (by positivity)
      _ = K^7:=by ring
      _ ≤ K^12:=pow_le_pow_right₀ hK1 (by norm_num)
      _ = _:=by ring
  have hRich':∀q:GridPoint,∃P':Finset GridPoint,∀hq:q∈Q,
      P'⊆pointFiber m D.P q ∧ P'.Nonempty∧
      ((pointFiber m D.P q).card:ℝ)≤(K^3)^4*P'.card∧
      ∀p∈P',(M:ℝ)/(K^3)^4≤((restrictCoarse m (V q) (D.rows p)).card:ℝ):=by
    intro q; by_cases hq:q∈Q
    · let Pq:=pointFiber m D.P q
      let z:=fun p=>((restrictCoarse m (V q) (D.rows p)).card:ℝ)
      have hWeight:∀T∈V q,(M:ℝ)*Pq.card/(8*K^2*(B.Mc:ℝ))≤coarseWeight m D.P q D.rows T:=by
        intro T hT
        apply (div_le_iff₀ (by positivity : 0<8*K^2*(B.Mc:ℝ))).2
        exact (hRich q (hQ hq) T ((hV q hq).1 hT)).trans_eq (by ring)
      have hSum:∑p∈Pq,z p=∑T∈V q,(coarseWeight m D.P q D.rows T:ℝ):=
        restrictCoarse_card_sum D.P q D.U (V q) D.rows D.row_sub (hVsub q hq)
      have hAvg:(M:ℝ)/(8*K^5)*Pq.card≤∑p∈Pq,z p:=by
        rw [hSum]
        calc
          _ = ((B.Mc:ℝ)/K^3)*((M:ℝ)*Pq.card/(8*K^2*B.Mc)):=by field_simp <;> ring
          _ ≤ ((H*N:ℕ):ℝ)*((M:ℝ)*Pq.card/(8*K^2*B.Mc)):=mul_le_mul_of_nonneg_right
            ((div_le_iff₀ (by positivity : 0<K^3)).2 (by simpa [mul_comm] using hRat)) (by positivity)
          _ = ∑T∈V q,((M:ℝ)*Pq.card/(8*K^2*B.Mc)):=by rw [Finset.sum_const,nsmul_eq_mul,(hV q hq).2.1]
          _ ≤ _:=Finset.sum_le_sum hWeight
      have hZ:∀p∈Pq,0≤z p∧z p≤M:=fun p hp=>⟨by dsimp [z]; positivity,by
        have h:z p≤(D.rows p).card:=by
          dsimp [z,restrictCoarse];exact_mod_cast Finset.card_filter_le _ _
        rwa [D.row_card p (Finset.mem_filter.mp hp).1] at h⟩
      obtain ⟨P',hP',hP'0,hP'l,hR⟩:=rich_points Pq (pointFiber_nonempty m (B.Q_sub (hQ hq))) z
        (show 0<(M:ℝ)/(8*K^5) by positivity) (show 0<(M:ℝ) by positivity) hZ hAvg
      have hh: (Pq.card:ℝ)/(16*K^5)≤P'.card:=by
        apply le_trans _ hP'l
        field_simp <;> ring_nf <;> exact le_rfl
      have hP'c:((Pq.card:ℝ))≤(K^3)^4*P'.card:=by
        have h:((Pq.card:ℝ))≤(P'.card:ℝ)*(16*K^5):=(div_le_iff₀ (by positivity)).1 hh
        exact h.trans (by rw [mul_comm ((K^3)^4)]; gcongr)
      refine ⟨P',fun _=>⟨hP',hP'0,hP'c,?_⟩⟩
      intro p hp
      have he:(M:ℝ)/(8*K^5)/2=(M:ℝ)/(16*K^5):=by field_simp <;> ring
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hPow).trans (he.symm ▸ hR p hp)
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose Good hGood using hRich'
  let B':ScaleCoarseData (K:=K^3) D:={
    Q:=Q,V:=V,Mc:=H*N,N:=B.N,Mc_pos:=Nat.mul_pos hHp hNp,N_pos:=B.N_pos,
    Q_pos:=hQp,Q_sub:=hQ.trans B.Q_sub,Q_mass:=hQmass,V_sub:=hVsub,
    V_card:=fun q hq=>(hV q hq).2.1,V_nc:=hVnc,
    V_inc:=fun q hq T hT=>B.V_inc q (hQ hq) T ((hV q hq).1 hT),
    V_weight:=fun q hq T hT=>B.V_weight q (hQ hq) T ((hV q hq).1 hT),
    Good:=Good,Good_pos:=fun q hq=>(hGood q hq).2.1,Good_sub:=fun q hq=>(hGood q hq).1,
    Good_mass:=fun q hq=>(hGood q hq).2.2.1,retained_mass:=fun q hq=>(hGood q hq).2.2.2 }
  exact ⟨B',H,N,hHp,hNp,rfl,fun q hq=>(hV q hq).2.2⟩

end
end R532.OS29
