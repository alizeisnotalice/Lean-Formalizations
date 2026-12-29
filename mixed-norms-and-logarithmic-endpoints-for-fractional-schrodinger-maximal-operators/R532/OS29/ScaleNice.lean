module
public import R532.OS29.StrongIncidenceGain

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Actual nice configuration with integer dyadic labels and bounded
incidence tolerance. Row cardinality is exact. -/
structure NiceConfig (n:ℕ)(s A C:ℝ)(M:ℕ) where
  P : Finset GridPoint
  U : Finset TubeLabel
  rows : GridPoint→Finset TubeLabel
  P_pos : P.Nonempty
  P_box : ∀p∈P,inBox n p
  row_sub : ∀p∈P,rows p⊆U
  row_card : ∀p∈P,(rows p).card=M
  row_nc : ∀p∈P,slopeNC (delta n) s A (rows p)
  row_inc : ∀p∈P,∀T∈rows p,incidence (delta n) C p T∧|gridX (delta n) T|≤1

def NiceConfig.used {n:ℕ}{s A C:ℝ}{M:ℕ}(D:NiceConfig n s A C M):Finset TubeLabel:=
    D.P.biUnion D.rows

theorem NiceConfig.used_subset {n:ℕ}{s A C:ℝ}{M:ℕ}(D:NiceConfig n s A C M):D.used⊆D.U:=by
  intro T hT; obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT; exact D.row_sub p hp hT

def tubeFiber (m:ℕ)(U:Finset TubeLabel)(T:TubeLabel):Finset TubeLabel:=
    U.filter (fun t=>coarseLabel m t=T)

def restrictCoarse (m:ℕ)(V row:Finset TubeLabel):Finset TubeLabel:=
    row.filter fun t=>coarseLabel m t∈V

theorem restrictCoarse_card_sum {m:ℕ}(P:Finset GridPoint)(Q:GridPoint)(U V:Finset TubeLabel)
    (rows:GridPoint→Finset TubeLabel)(hsub:∀p∈P,rows p⊆U)(hV:V⊆U.image (coarseLabel m)):
    (∑p∈pointFiber m P Q,((restrictCoarse m V (rows p)).card:ℝ))=
      ∑T∈V,(coarseWeight m P Q rows T:ℝ):=by
  classical
  have h: (U.image (coarseLabel m)).filter (fun t=>t∈V)=V:=by
    ext T; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨hV h,h⟩⟩
  have hh:=coarseWeight_sum m P Q U rows hsub (fun t=>t∈V)
  convert hh.symm using 1
  · apply Finset.sum_congr rfl
    intro p hp
    apply congrArg (fun S:Finset TubeLabel=>(S.card:ℝ))
    ext t; simp [restrictCoarse]
  · apply Finset.sum_congr
    · ext t; simp only [Finset.mem_filter]; exact ⟨fun ht=>⟨hV ht,ht⟩,And.right⟩
    · intro t ht; rfl

theorem tubeFiber_count_sum (m:ℕ)(U:Finset TubeLabel)(V:Finset TubeLabel)
    (hV:V⊆U.image (coarseLabel m)):
    ∑T∈V,(tubeFiber m U T).card≤U.card:=by
  calc
    _ ≤ ∑T∈U.image (coarseLabel m),(tubeFiber m U T).card:=
      Finset.sum_le_sum_of_subset_of_nonneg hV (fun _ _ _=>Nat.zero_le _)
    _ = _:=by unfold tubeFiber; exact (Finset.card_eq_sum_card_image (coarseLabel m) U).symm

theorem coarse_group_weight {P:Finset GridPoint}{U V:Finset TubeLabel}
    {rows:GridPoint→Finset TubeLabel}(hV:V⊆U):
    ∑T∈V,((fiber P rows T).card:ℝ)=∑p∈P,((rows p∩V).card:ℝ):=by
  let rows':=fun p=>rows p∩V
  have hs:∀p∈P,rows' p⊆V:=fun _ _=>Finset.inter_subset_right
  have hf:∀T∈V,fiber P rows' T=fiber P rows T:=by
    intro T hT
    ext p; simp [fiber,rows',hT]
  have h:=fiber_card_sum P V rows' hs
  rw [←h]
  exact Finset.sum_congr rfl fun T hT=>by rw [hf T hT]

structure ScaleCoarseData {n m M:ℕ}{s A C K:ℝ}(D:NiceConfig (n+m) s A C M) where
  Q : Finset GridPoint
  V : GridPoint→Finset TubeLabel
  Mc : ℕ
  N : ℕ
  Mc_pos : 0<Mc
  N_pos : 0<N
  Q_pos : Q.Nonempty
  Q_sub : Q⊆D.P.image (coarseLabel m)
  Q_mass : ((D.P.image (coarseLabel m)).card:ℝ)≤K^3*Q.card
  V_sub : ∀q∈Q,V q⊆D.U.image (coarseLabel m)
  V_card : ∀q∈Q,(V q).card=Mc
  V_nc : ∀q∈Q,slopeNC (delta n) s (A*K^4) (V q)
  V_inc : ∀q∈Q,∀T∈V q,incidence (delta n) (C+4) q T∧|gridX (delta n) T|≤1
  V_weight : ∀q∈Q,∀T∈V q,N≤(tubeFiber m D.U T).card∧(tubeFiber m D.U T).card<2*N
  Good : GridPoint→Finset GridPoint
  Good_pos : ∀q∈Q,(Good q).Nonempty
  Good_sub : ∀q∈Q,Good q⊆pointFiber m D.P q
  Good_mass : ∀q∈Q,((pointFiber m D.P q).card:ℝ)≤K^4*(Good q).card
  retained_mass : ∀q∈Q,∀p∈Good q,(M:ℝ)/K^4≤((restrictCoarse m (V q) (D.rows p)).card:ℝ)

theorem actual_coarse_scale (n m J M:ℕ){s A C K:ℝ}
    (hs:0≤s)(hs1:s≤1)(hA:1≤A)(hC:0≤C)(hK:4≤K)(hKJ:(2*J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig (n+m) s A C M)(hPcard:D.P.card≤2^J)(hUcard:D.U.card≤2^J):
    Nonempty (ScaleCoarseData (K:=K) D):=by
  let Q₀:=D.P.image (coarseLabel m)
  let U:=D.U.image (coarseLabel m)
  have hQ₀:Q₀.Nonempty:=D.P_pos.image _
  have hK1:1≤K:=by linarith
  have hKp:0<K:=by linarith
  have hAp:0<A:=by linarith
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hJ:(J+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) J]
  have hJ2:((2*J:ℕ):ℝ)+1≤K:=by simpa using hKJ
  have h2s:(2:ℝ)^s≤2:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs1
  have hMax:∀q T,coarseWeight m D.P q D.rows T≤2^(2*J):=by
    intro q T
    unfold coarseWeight
    calc
      _ ≤ ∑p∈pointFiber m D.P q,D.U.card:=Finset.sum_le_sum fun p hp=>
        (Finset.card_filter_le _ _).trans (Finset.card_le_card (D.row_sub p (Finset.mem_filter.mp hp).1))
      _ = (pointFiber m D.P q).card*D.U.card:=by simp
      _ ≤ (2^J)*(2^J):=Nat.mul_le_mul ((Finset.card_filter_le _ _).trans hPcard) hUcard
      _ = _:=by rw [show 2*J=J+J by omega,pow_add]
  have hRows:∀q:GridPoint,∃V:Finset TubeLabel,∀hq:q∈Q₀,
      V⊆U∧V.Nonempty∧slopeNC (delta n) s (A*K^2) V∧
      ∀T∈V,incidence (delta n) (C+4) q T∧|gridX (delta n) T|≤1∧
        (M:ℝ)*(pointFiber m D.P q).card≤(2*K*V.card)*(coarseWeight m D.P q D.rows T):=by
    intro q
    by_cases hq:q∈Q₀
    · obtain ⟨V,hV,hV0,hVNC,hVring⟩:=actual_coarse_row_general n m (2*J) hs hA hC hMp D.P q hq D.U D.rows D.row_sub D.P_box
        D.row_nc (fun p hp=>by rw [D.row_card p hp]) D.row_inc (fun T hT=>hMax q T)
      have hCoef:2*(((2*J:ℕ):ℝ)+1)*A*2^s≤A*K^2:=by
        calc
          _ ≤ 2*K*A*2:=by gcongr
          _ = A*(K*4):=by ring
          _ ≤ A*(K*K):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hKp.le) hAp.le
          _ = _:=by ring
      refine ⟨V,fun _=>⟨hV,hV0,slopeNC_enlarge (delta_pos n) hCoef hVNC,?_⟩⟩
      intro T hT
      obtain ⟨h1,h2,h3⟩:=hVring T hT
      exact ⟨h1,h2,h3.trans (by gcongr)⟩
    · exact ⟨∅,fun h=>False.elim (hq h)⟩
  choose V₀ hV₀ using hRows
  have hVcard:∀q∈Q₀,0<(V₀ q).card∧(V₀ q).card≤2^J:=by
    intro q hq
    exact ⟨(hV₀ q hq).2.1.card_pos,(Finset.card_le_card (hV₀ q hq).1).trans (Finset.card_image_le.trans hUcard)⟩
  obtain ⟨Q₁,hQ₁sub,hQ₁0,hQ₁mass,c,hc,hV₀card⟩:=uniform_cardinality_bucket Q₀ hQ₀ (fun q=>(V₀ q).card) J hVcard
  have hcp:0<(c:ℝ):=by exact_mod_cast hc
  let fine:=fun T=>(tubeFiber m D.U T).card
  let g:=fun T=>Nat.log 2 (fine T)
  have hfine:∀T∈U,0<fine T∧fine T≤2^J:=by
    intro T hT
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
    exact ⟨Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩,(Finset.card_filter_le _ _).trans hUcard⟩
  have hg:∀T∈U,g T≤J:=by
    intro T hT
    have h:=Nat.log_mono_right (b:=2) (hfine T hT).2
    rwa [Nat.log_pow (by norm_num : 1<2)] at h
  let degree:=fun T=>(fiber Q₁ V₀ T).card
  have hDeg:∑T∈U,(degree T:ℝ)=∑q∈Q₁,((V₀ q).card:ℝ):=fiber_card_sum Q₁ U V₀ (fun q hq=>(hV₀ q (hQ₁sub hq)).1)
  obtain ⟨k,hk,hMass⟩:=weighted_class U g J degree hg
  let H:=U.filter (fun T=>g T=k)
  let N:=2^k
  have hNp:0<N:=by positivity
  have hBucket:∀T∈H,N≤fine T∧fine T<2*N:=by
    intro T hT
    obtain ⟨hT',hk'⟩:=Finset.mem_filter.mp hT
    have h1:=Nat.pow_log_le_self 2 (hfine T hT').1.ne'
    have h2:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (fine T)
    change Nat.log 2 (fine T)=k at hk'
    rw [hk'] at h1 h2
    exact ⟨h1,by simpa [N,pow_succ,Nat.mul_comm] using h2⟩
  let V₁:=fun q=>V₀ q∩H
  have hMass':(∑T∈U,(degree T:ℝ))≤(J+1:ℝ)*(∑T∈H,(degree T:ℝ)):=by exact_mod_cast hMass
  have hSum:∑T∈H,(degree T:ℝ)=∑q∈Q₁,((V₁ q).card:ℝ):=coarse_group_weight (Finset.filter_subset _ _)
  have hLow:(c:ℝ)*Q₁.card≤∑T∈U,(degree T:ℝ):=by
    rw [hDeg]
    simpa [nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=Q₁) (f:=fun _=>(c:ℝ)) (g:=fun q=>((V₀ q).card:ℝ))
      (fun q hq=>by exact_mod_cast (hV₀card q hq).1)
  have hL:(c:ℝ)/K*Q₁.card≤∑q∈Q₁,((V₁ q).card:ℝ):=by
    rw [hSum] at hMass'
    have hh:=hLow.trans hMass'
    have hc':0≤∑q∈Q₁,((V₁ q).card:ℝ):=Finset.sum_nonneg fun _ _=>by positivity
    have hh':(c:ℝ)*Q₁.card≤K*(∑q∈Q₁,((V₁ q).card:ℝ)):=hh.trans (mul_le_mul_of_nonneg_right hJ hc')
    apply (mul_le_mul_iff_left₀ hKp).mp
    simpa [div_mul_eq_mul_div,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc, hKp.ne'] using hh'
  obtain ⟨Q,hQsub,hQ0,hQmass,hQrich⟩:=rich_points Q₁ hQ₁0 (fun q=>((V₁ q).card:ℝ))
    (show 0<(c:ℝ)/K by positivity) (show 0<2*(c:ℝ) by positivity)
    (fun q hq=>⟨by positivity,(by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : ((V₁ q).card:ℝ)≤(V₀ q).card).trans
      (by exact_mod_cast (hV₀card q hq).2.le)⟩) hL
  have hQmass':(Q₁.card:ℝ)≤K^2*Q.card:=by
    have he:(c:ℝ)/K*Q₁.card/(2*(2*(c:ℝ)))=(Q₁.card:ℝ)/(4*K):=by field_simp <;> ring
    rw [he] at hQmass
    have hh: (Q₁.card:ℝ)≤Q.card*(4*K):=(div_le_iff₀ (by positivity)).1 hQmass
    have h:4*K≤K^2:=by nlinarith
    exact hh.trans (by rw [mul_comm (K^2)]; gcongr)
  have hQtot:(Q₀.card:ℝ)≤K^3*Q.card:=by
    calc
      _ ≤ (J+1:ℝ)*Q₁.card:=hQ₁mass
      _ ≤ K*(K^2*Q.card):=by gcongr
      _ = _:=by ring
  let S:=Q.image (fun q=>(V₁ q).card)
  have hS:S.Nonempty:=hQ0.image _
  let Mc:=S.min' hS
  have hMcL:(c:ℝ)/(2*K)≤Mc:=by
    obtain ⟨q,hq,h⟩:=Finset.mem_image.mp (Finset.min'_mem S hS)
    change (c:ℝ)/(2*K)≤(S.min' hS:ℕ)
    rw [←h,show (c:ℝ)/(2*K)=(c:ℝ)/K/2 by ring]
    exact hQrich q hq
  have hMc:0<Mc:=by
    have h':0<(Mc:ℝ):=(by positivity : 0<(c:ℝ)/(2*K)).trans_le hMcL
    exact_mod_cast h'
  have hTrim:∀q:GridPoint,∃V:Finset TubeLabel,∀hq:q∈Q,V⊆V₁ q∧V.card=Mc:=by
    intro q; by_cases hq:q∈Q
    · obtain ⟨V,hV,hVc⟩:=Finset.exists_subset_card_eq (Finset.min'_le S (V₁ q).card (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
      exact ⟨V,fun _=>⟨hV,hVc⟩⟩
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose V hV using hTrim
  have hVS:∀q∈Q,V q⊆V₀ q:=fun q hq=>(hV q hq).1.trans Finset.inter_subset_left
  have hVH:∀q∈Q,V q⊆H:=fun q hq=>(hV q hq).1.trans Finset.inter_subset_right
  have hVU:∀q∈Q,V q⊆U:=fun q hq=>(hVH q hq).trans (Finset.filter_subset _ _)
  have hVratio:∀q∈Q,((V₀ q).card:ℝ)≤K^2*(V q).card:=by
    intro q hq
    have hh: (c:ℝ)≤(Mc:ℝ)*(2*K):=(div_le_iff₀ (by positivity)).1 hMcL
    rw [(hV q hq).2]
    calc
      _ ≤ 2*(c:ℝ):=by exact_mod_cast (hV₀card q (hQsub hq)).2.le
      _ ≤ 2*((Mc:ℝ)*(2*K)):=mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ _:=by
        have h:4*K≤K^2:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h (show 0≤(Mc:ℝ) by positivity)]
  have hVNC:∀q∈Q,slopeNC (delta n) s (A*K^4) (V q):=by
    intro q hq
    have hh:=slopeNC_subset (hVS q hq) (show 0≤A*K^2 by positivity)
      (fun r hr=>(delta_pos n).le.trans hr) (hVratio q hq) (hV₀ q (hQ₁sub (hQsub hq))).2.2.1
    simpa only [show A*K^2*K^2=A*K^4 by ring] using hh
  have hRich:∀q:GridPoint,∃P':Finset GridPoint,∀hq:q∈Q,
      P'⊆pointFiber m D.P q ∧ P'.Nonempty∧
      ((pointFiber m D.P q).card:ℝ)≤K^4*P'.card∧
      ∀p∈P',(M:ℝ)/K^4≤((restrictCoarse m (V q) (D.rows p)).card:ℝ):=by
    intro q; by_cases hq:q∈Q
    · have hq₀:=hQ₁sub (hQsub hq)
      let Pq:=pointFiber m D.P q
      let z:=fun p=>((restrictCoarse m (V q) (D.rows p)).card:ℝ)
      have hWeight:∀T∈V q,(M:ℝ)*Pq.card/(4*K*c)≤coarseWeight m D.P q D.rows T:=by
        intro T hT
        have hh:=((hV₀ q hq₀).2.2.2 T (hVS q hq hT)).2.2
        have hCard:((V₀ q).card:ℝ)≤2*c:=by exact_mod_cast (hV₀card q (hQsub hq)).2.le
        have hu:2*K*(V₀ q).card≤4*K*c:=by nlinarith [mul_le_mul_of_nonneg_left hCard (show 0≤2*K by positivity)]
        apply (div_le_iff₀ (by positivity : 0<4*K*(c:ℝ))).2
        calc
          _ ≤ (2*K*(V₀ q).card)*(coarseWeight m D.P q D.rows T):=hh
          _ ≤ (4*K*c)*(coarseWeight m D.P q D.rows T):=mul_le_mul_of_nonneg_right hu (by positivity)
          _ = _:=by ring
      have hSum:∑p∈Pq,z p=∑T∈V q,(coarseWeight m D.P q D.rows T:ℝ):=
        restrictCoarse_card_sum D.P q D.U (V q) D.rows D.row_sub (hVU q hq)
      have hAvg:(M:ℝ)/(8*K^2)*Pq.card≤∑p∈Pq,z p:=by
        rw [hSum]
        calc
          _ = ((c:ℝ)/(2*K))*((M:ℝ)*Pq.card/(4*K*c)):=by field_simp <;> ring
          _ ≤ (Mc:ℝ)*((M:ℝ)*Pq.card/(4*K*c)):=mul_le_mul_of_nonneg_right hMcL (by positivity)
          _ = ∑T∈V q,((M:ℝ)*Pq.card/(4*K*c)):=by rw [Finset.sum_const,nsmul_eq_mul,(hV q hq).2]
          _ ≤ _:=Finset.sum_le_sum hWeight
      have hZ:∀p∈Pq,0≤z p∧z p≤M:=fun p hp=>⟨by dsimp [z]; positivity,by
        have h: z p≤(D.rows p).card:=by
          dsimp [z,restrictCoarse]
          exact_mod_cast Finset.card_filter_le _ _
        rwa [D.row_card p (Finset.mem_filter.mp hp).1] at h⟩
      obtain ⟨P',hP',hP'0,hP'l,hR⟩:=rich_points Pq (pointFiber_nonempty m hq₀) z
        (show 0<(M:ℝ)/(8*K^2) by positivity) hMp hZ hAvg
      have hh: (Pq.card:ℝ)/(16*K^2)≤P'.card:=by
        apply le_trans _ hP'l
        field_simp <;> ring_nf <;> exact le_rfl
      have hK4:16*K^2≤K^4:=by
        rw [show K^4=K^2*K^2 by ring]
        have h:16≤K^2:=by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h (show 0≤K^2 by positivity)]
      have hP'c:((Pq.card:ℝ))≤K^4*P'.card:=by
        have h:((Pq.card:ℝ))≤(P'.card:ℝ)*(16*K^2):=(div_le_iff₀ (by positivity)).1 hh
        exact h.trans (by rw [mul_comm (K^4)]; gcongr)
      refine ⟨P',fun _=>⟨hP',hP'0,hP'c,?_⟩⟩
      intro p hp
      have he:(M:ℝ)/(8*K^2)/2=(M:ℝ)/(16*K^2):=by field_simp <;> ring
      exact (div_le_div_of_nonneg_left hMp.le (by positivity) hK4).trans (he.symm ▸ hR p hp)
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose Good hGood using hRich
  exact ⟨{
    Q:=Q,V:=V,Mc:=Mc,N:=N,Mc_pos:=hMc,N_pos:=hNp,Q_pos:=hQ0,Q_sub:=hQsub.trans hQ₁sub,Q_mass:=hQtot,
    V_sub:=hVU,V_card:=fun q hq=>(hV q hq).2,V_nc:=hVNC,
    V_inc:=fun q hq T hT=>⟨((hV₀ q (hQ₁sub (hQsub hq))).2.2.2 T (hVS q hq hT)).1,
      ((hV₀ q (hQ₁sub (hQsub hq))).2.2.2 T (hVS q hq hT)).2.1⟩,
    V_weight:=fun q hq T hT=>hBucket T (hVH q hq hT),
    Good:=Good,Good_pos:=fun q hq=>(hGood q hq).2.1,Good_sub:=fun q hq=>(hGood q hq).1,
    Good_mass:=fun q hq=>(hGood q hq).2.2.1,retained_mass:=fun q hq=>(hGood q hq).2.2.2 }⟩

end
end R532.OS29
