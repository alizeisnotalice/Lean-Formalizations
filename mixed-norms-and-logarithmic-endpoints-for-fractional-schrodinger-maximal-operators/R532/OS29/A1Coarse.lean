module
public import R532.OS29.A1Data

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3200000

theorem pointNC_enlarge {d t A B:ℝ}(hd:0<d)(hAB:A≤B){P:Finset GridPoint}(hP:pointNC d t A P):
    pointNC d t B P:=by
  intro p r hr
  exact (hP p r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans_le hr).le _)) (by positivity))

theorem slopeNC_enlarge {d t A B:ℝ}(hd:0<d)(hAB:A≤B){P:Finset TubeLabel}(hP:slopeNC d t A P):
    slopeNC d t B P:=by
  intro p r hr
  exact (hP p r hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (hd.trans_le hr).le _)) (by positivity))

structure A1CoarseData {n:ℕ}{s t K C:ℝ}(D:A1Input n s t K C) where
  fineRows : GridPoint→Finset TubeLabel
  fine_good : ∀p∈D.P,fineRows p⊆D.rows p ∧ ((delta n)^(-s))^2/K^2≤(fineRows p).card ∧
    ((fineRows p).card:ℝ)≤((delta n)^(-s))^2 ∧ slopeNC (delta (2*n)) s (K^2) (fineRows p) ∧
    Set.InjOn (gridX (delta (2*n))) (fineRows p)
  Q : Finset GridPoint
  V : GridPoint→Finset TubeLabel
  Q_sub : Q⊆D.P.image (coarseLabel n)
  Q_pos : Q.Nonempty
  Q_lower : (delta n)^(-t)/K^3≤Q.card
  Q_upper : (Q.card:ℝ)≤K*(delta n)^(-t)
  Q_nc : pointNC (delta n) t (K^6) Q
  V_sub : ∀q∈Q,V q⊆D.U.image (coarseLabel n)
  V_lower : ∀q∈Q,(delta n)^(-s)/K^5≤(V q).card
  V_upper : ∀q∈Q,((V q).card:ℝ)≤K^16*(delta n)^(-s)
  V_nc : ∀q∈Q,slopeNC (delta n) s (K^5) (V q)
  V_inc : ∀q∈Q,∀T∈V q,incidence (delta n) (C+4) q T∧|gridX (delta n) T|≤1
  V_rich : ∀q∈Q,∀T∈V q,((delta n)^(-s)/K^20)*(pointFiber n D.P q).card≤coarseWeight n D.P q fineRows T
  V_energy : ∀q∈Q,∀T∈V q,directionEnergy (delta n) s (localPoints n D.P q) T≤K^11*((pointFiber n D.P q).card:ℝ)^2

theorem actual_A1_coarse (n:ℕ){s t K C:ℝ}(hs:0≤s)(hs1:s≤1)(hst:s≤t)(ht2:t≤2)
    (hC:1≤C)(hK:64≤K)(hKbase:K≤(2:ℝ)^n)(hKindex:(6*n+1:ℝ)≤K)(hKC:8*(C+4)≤K)
    (D:A1Input n s t K C):
    Nonempty (A1CoarseData D):=by
  let d:=delta n
  let v:=d^(-s)
  let w:=d^(-t)
  let U:=D.U.image (coarseLabel n)
  have hdp:=delta_pos n
  have hv:0<v:=Real.rpow_pos_of_pos hdp _
  have hw:0<w:=Real.rpow_pos_of_pos hdp _
  have hKp:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hK2:0<K^2:=by positivity
  have ht:0≤t:=hs.trans hst
  have hs2:(2:ℝ)^s≤2:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs1
  have ht2' :(2:ℝ)^t≤4:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) ht2
    norm_num at h; exact h
  have ht3:(3:ℝ)^t≤9:=by
    have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) ht2
    norm_num at h; exact h
  have h32:(32:ℝ)^s≤32:=by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤32) hs1
  have hCpow:(8*(C+4))^s≤K:=loss_rpow_le hK1 (by linarith) hKC hs1
  have hN:(n+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hJ:(6*n+1:ℝ)≤K:=hKindex
  have hJc:(3*n+1:ℝ)≤K:=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have hvB:v≤(2:ℝ)^n:=delta_inv_pow_le_base n hs1
  obtain ⟨F,hF⟩:=A1_fine_rows hs (by linarith) D
  have hFsub:∀p∈D.P,F p⊆D.U:=fun p hp=>(hF p hp).1.trans (D.row_sub p hp)
  have hFNC:∀p∈D.P,slopeNC (delta (2*n)) s (K^2) (F p):=fun p hp=>(hF p hp).2.2.2.1
  have hFinc:∀p∈D.P,∀T∈F p,incidence (delta (2*n)) C p T∧|gridX (delta (2*n)) T|≤1:=
    fun p hp T hT=>D.row_inc p hp T ((hF p hp).1 hT)
  obtain ⟨Q₀,hQ₀sub,hQ₀pos,hQ₀l,hQ₀nc,hQ₀fib⟩:=
    actual_coarse_heavy_points n ht hK1 D.P D.point_pos D.point_nc D.point_box D.point_cover
  have hQ₀lower:w/K^2≤Q₀.card:=by
    apply le_trans _ hQ₀l
    exact div_le_div_of_nonneg_left hw.le (by positivity) (by nlinarith)
  have hQ₀NC:pointNC d t (K^5) Q₀:=pointNC_enlarge hdp (by
    calc
      _ ≤ 4*K^3*9:=mul_le_mul_of_nonneg_left ht3 (by positivity)
      _ ≤ K^3*K^2:=by
        have h:36≤K^2:=by nlinarith
        have hh:=mul_le_mul_of_nonneg_left h (show 0≤K^3 by positivity)
        linarith
      _ = _:=by ring) hQ₀nc
  have hQlocal:∀q∈Q₀,pointNC d t (K^3) (localPoints n D.P q):=by
    intro q hq
    apply pointNC_enlarge hdp _ (hQ₀fib q hq).2.2
    calc
      _ ≤ 2*K^2*4:=mul_le_mul_of_nonneg_left ht2' (by positivity)
      _ ≤ K^2*K:=by nlinarith [mul_le_mul_of_nonneg_left (show 8≤K by linarith) hK2.le]
      _ = _:=by ring
  have hPbound:(D.P.card:ℝ)≤((2:ℝ)^n)^4:=by
    have h:=gridBox_card (2*n) D.P D.point_box
    have hh:(D.P.card:ℝ)≤((2:ℝ)^(2*n))^2:=by exact_mod_cast h
    exact hh.trans_eq (by rw [pow_mul']; ring)
  have hMax:∀q,∀T∈U,coarseWeight n D.P q F T≤2^(6*n):=by
    intro q T hT
    have hh:(coarseWeight n D.P q F T:ℝ)≤((2:ℝ)^n)^6:=by
      unfold coarseWeight
      push_cast
      calc
        _ ≤ ∑p∈pointFiber n D.P q,v^2:=Finset.sum_le_sum fun p hp=>
          (by exact_mod_cast Finset.card_filter_le (F p) _ :
            (((F p).filter fun t=>coarseLabel n t=T).card:ℝ)≤(F p).card).trans (hF p (Finset.mem_filter.mp hp).1).2.2.1
        _ = ((pointFiber n D.P q).card:ℝ)*v^2:=by simp [nsmul_eq_mul]
        _ ≤ (D.P.card:ℝ)*v^2:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le D.P _) (by positivity)
        _ ≤ ((2:ℝ)^n)^4*((2:ℝ)^n)^2:=by gcongr
        _ = _:=by ring
    rw [←pow_mul'] at hh
    exact_mod_cast hh
  have hrows:∀q:GridPoint,∃V:Finset TubeLabel,∀hq:q∈Q₀,
      V⊆U∧V.Nonempty∧slopeNC d s (K^4) V∧v/K^4≤V.card∧
        ∀T∈V,incidence d (C+4) q T∧|gridX d T|≤1∧
          (v^2/K^2)*((pointFiber n D.P q).card:ℝ)≤(2*(6*n+1:ℝ)*V.card)*(coarseWeight n D.P q F T):=by
    intro q
    by_cases hq:q∈Q₀
    · obtain ⟨V,hVsub,hV0,hVnc,hVl,hV⟩:=actual_coarse_row n (6*n) hs (loss_one_le hK1 2) (by linarith)
        (show 0<v^2/K^2 by positivity) D.P q (hQ₀sub hq) D.U F hFsub D.point_box hFNC
        (fun p hp=>(hF p hp).2.1) hFinc (hMax q)
      have hNc:2*(6*n+1:ℝ)*K^2*2^s≤K^4:=by
        calc
          _ ≤ 2*K*K^2*2:=by gcongr
          _ ≤ K^3*K:=by nlinarith [mul_le_mul_of_nonneg_left (show 4≤K by linarith) (show 0≤K^3 by positivity)]
          _ = _:=by ring
      refine ⟨V,fun _=>⟨hVsub,hV0,slopeNC_enlarge hdp (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hNc) hVnc,?_,?_⟩⟩
      · apply le_trans _ hVl
        exact div_le_div_of_nonneg_left hv.le (by positivity) (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using hNc)
      · simpa [Nat.cast_mul] using hV
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose R hR using hrows
  have hUcard:∀q∈Q₀,(R q).card≤2^(3*n):=by
    intro q hq
    have hu:(R q).card≤U.card:=Finset.card_le_card (hR q hq).1
    have hh:((R q).card:ℝ)≤((2:ℝ)^n)^3:=by
      calc
        _ ≤ (U.card:ℝ):=by exact_mod_cast hu
        _ ≤ K*v^2:=D.tube_cover
        _ ≤ (2:ℝ)^n*((2:ℝ)^n)^2:=by gcongr
        _ = _:=by ring
    rw [←pow_mul'] at hh
    exact_mod_cast hh
  have hQBox:∀q∈Q₀,inBox n q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQ₀sub hq)
    exact coarseLabel_box n (D.point_box p hp)
  obtain ⟨Q,hQQ,hQpos,hQratio,hQnc,hQrows⟩:=actual_uniform_coarse_rows n (3*n) hs hst
    (loss_one_le hK1 4) (show 0≤K^5 by positivity) (show 1≤C+4 by linarith)
    (show 0<v/K^4 by positivity) Q₀ hQ₀pos U R hQ₀NC
    (fun p hp q hq=>box_dist_le_one (hQBox p hp) (hQBox q hq))
    (fun p hp=>(hR p hp).1) (fun p hp=>(hR p hp).2.2.1)
    (fun p hp=>⟨(hR p hp).2.2.2.1,hUcard p hp⟩)
    (fun p hp T hT=>⟨((hR p hp).2.2.2.2 T hT).1,((hR p hp).2.2.2.2 T hT).2.1⟩)
  have hQsubset:Q⊆D.P.image (coarseLabel n):=hQQ.trans hQ₀sub
  have hQlower:w/K^3≤Q.card:=by
    have hh:w/K^2≤(3*n+1:ℝ)*Q.card:=hQ₀lower.trans (by simpa using hQratio)
    have hh':w/K^2≤K*(Q.card:ℝ):=hh.trans (mul_le_mul_of_nonneg_right hJc (by positivity))
    apply (div_le_iff₀ (by positivity : 0<K^3)).2
    have h:= (div_le_iff₀ hK2).1 hh'
    nlinarith
  have hQupper:(Q.card:ℝ)≤K*w:=(by exact_mod_cast Finset.card_le_card hQsubset : (Q.card:ℝ)≤_).trans D.point_cover
  have hQnc':pointNC d t (K^6) Q:=pointNC_enlarge hdp (by
    calc
      _ ≤ K^5*K:=mul_le_mul_of_nonneg_left (by simpa using hJc) (by positivity)
      _ = _:=by ring) hQnc
  have hRu:∀q∈Q,((R q).card:ℝ)≤K^16*v:=by
    intro q hq
    have hh:((R q).card:ℝ)≤4*(U.card:ℝ)*K^4*(8*(C+4)*d)^s*((n+1:ℝ)*(K^5*(3*n+1:ℝ))*2^s):=by
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using (hQrows q hq).2
    have hpow:(8*(C+4)*d)^s≤K*d^s:=by
      rw [Real.mul_rpow (by positivity) hdp.le]
      exact mul_le_mul_of_nonneg_right hCpow (by positivity)
    have hInv:d^s*v=1:=abs_rpow_inverse hdp
    calc
      _ ≤ 4*(K*v^2)*K^4*(K*d^s)*((K)*(K^5*K)*2):=hh.trans (by gcongr; exact D.tube_cover)
      _ = 8*K^13*v:=by calc
          _ = 8*K^13*v*(d^s*v):=by ring
          _ = _:=by rw [hInv,mul_one]
      _ ≤ K^14*v:=by
        have h:8*K^13≤K^14:=by
          rw [show K^14=K^13*K by ring]
          have hh:=mul_le_mul_of_nonneg_left (show 8≤K by linarith) (show 0≤K^13 by positivity)
          linarith
        exact mul_le_mul_of_nonneg_right h hv.le
      _ ≤ _:=mul_le_mul_of_nonneg_right (pow_growth hK1 (by omega)) hv.le
  have hGood:∀q:GridPoint,∃V:Finset TubeLabel,∀hq:q∈Q,
      V⊆R q∧v/K^5≤V.card∧(V.card:ℝ)≤K^16*v∧slopeNC d s (K^5) V∧
      ∀T∈V,incidence d (C+4) q T∧|gridX d T|≤1∧
        (v/K^20)*((pointFiber n D.P q).card:ℝ)≤coarseWeight n D.P q F T∧
        directionEnergy d s (localPoints n D.P q) T≤K^11*((pointFiber n D.P q).card:ℝ)^2:=by
    intro q
    by_cases hq:q∈Q
    · have hq₀:=hQQ hq
      have hqNC:=hQlocal q hq₀
      obtain ⟨V,hVR,hVhalf,hVenergy⟩:=actual_A6_good_directions n hs hst
        (loss_one_le hK1 4) (show 0≤K^3 by positivity) (localPoints n D.P q) hqNC
        (fun p hp p' hp'=>box_dist_le_one
          (by obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp; exact localLabel_box n a)
          (by obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp'; exact localLabel_box n a))
        (R q) (hR q hq₀).2.2.1 (fun T hT=>((hR q hq₀).2.2.2.2 T hT).2.1)
      have hVl:v/K^5≤V.card:=by
        have hh:v/K^4≤(R q).card:=(hR q hq₀).2.2.2.1
        have hh':v/K^4/2≤V.card:=by linarith
        apply le_trans _ hh'
        rw [div_div]
        exact div_le_div_of_nonneg_left hv.le (by positivity) (by rw [show K^5=K^4*K by ring]; gcongr; linarith)
      have hVNC:slopeNC d s (K^5) V:=slopeNC_enlarge hdp (by rw [show K^5=K^4*K by ring]; gcongr; linarith)
        (slopeNC_subset hVR (show 0≤K^4 by positivity) (fun r hr=>hdp.le.trans hr)
          (by linarith : ((R q).card:ℝ)≤2*V.card) (hR q hq₀).2.2.1)
      refine ⟨V,fun _=>⟨hVR,hVl,(by exact_mod_cast Finset.card_le_card hVR : (V.card:ℝ)≤(R q).card).trans (hRu q hq),hVNC,?_⟩⟩
      intro T hT
      have hData:=(hR q hq₀).2.2.2.2 T (hVR hT)
      refine ⟨hData.1,hData.2.1,?_,?_⟩
      · have hmul:2*(6*n+1:ℝ)*(R q).card≤K^18*v:=by
          calc
            _ ≤ 2*K*(K^16*v):=by gcongr; exact hRu q hq
            _ = 2*(K^17*v):=by ring
            _ ≤ K*(K^17*v):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = _:=by ring
        have hwt:0≤(coarseWeight n D.P q F T:ℝ):=by positivity
        have hh:=hData.2.2.trans (mul_le_mul_of_nonneg_right hmul hwt)
        have hV:0<K^18*v:=by positivity
        apply (mul_le_mul_iff_left₀ hV).mp
        calc
          _ = (v^2/K^2)*((pointFiber n D.P q).card:ℝ):=by field_simp <;> ring
          _ ≤ _:=by simpa [mul_comm, mul_left_comm,mul_assoc] using hh
      · have hcoeff:2*(n+1:ℝ)^2*K^4*K^3*32^s≤K^11:=by
          calc
            _ ≤ 2*K^2*K^4*K^3*32:=by gcongr
            _ = 64*K^9:=by ring
            _ ≤ K*K^9:=mul_le_mul_of_nonneg_right hK (by positivity)
            _ ≤ _:=by rw [show K*K^9=K^10 by ring]; exact pow_growth hK1 (by omega)
        have he:=hVenergy T hT (localPoints n D.P q) (by exact Finset.Subset.rfl)
        rw [pointFiber_local_card] at he
        exact he.trans (mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using hcoeff) (by positivity))
    · exact ⟨∅,fun hp=>False.elim (hq hp)⟩
  choose V hV using hGood
  refine ⟨{
    fineRows := F
    fine_good := hF
    Q := Q
    V := V
    Q_sub := hQsubset
    Q_pos := hQpos
    Q_lower := hQlower
    Q_upper := hQupper
    Q_nc := hQnc'
    V_sub := fun q hq=>(hV q hq).1.trans (hR q (hQQ hq)).1
    V_lower := fun q hq=>(hV q hq).2.1
    V_upper := fun q hq=>(hV q hq).2.2.1
    V_nc := fun q hq=>(hV q hq).2.2.2.1
    V_inc := fun q hq T hT=>⟨((hV q hq).2.2.2.2 T hT).1,((hV q hq).2.2.2.2 T hT).2.1⟩
    V_rich := fun q hq T hT=>((hV q hq).2.2.2.2 T hT).2.2.1
    V_energy := fun q hq T hT=>((hV q hq).2.2.2.2 T hT).2.2.2 }⟩

end
end R532.OS29
